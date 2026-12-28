module

public import LinearFlow.Flow.Obs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 4.1: grouping the eigenvalues by size

The ordered eigenvalues along a tame trajectory are definable observations. We group them
into block `0` (finite limit) and blocks `1, …, m` of increasing size, choose one
eigenvalue in each unbounded block as its scale, and prove (4.1)-(4.3).
-/

@[expose] public section


open Set Filter Topology Finset Asymptotics
open DefinableGradient

noncomputable section
namespace LinearFlow

/-- A total preorder on a finite type with least element `i₀` is given by a rank function
onto an initial segment `0, …, m`. -/
theorem exists_rank {ι : Type*} [Fintype ι] (le : ι → ι → Prop) (hrefl : ∀ i, le i i)
    (htrans : ∀ i j k, le i j → le j k → le i k) (htot : ∀ i j, le i j ∨ le j i)
    (i₀ : ι) (hmin : ∀ j, le i₀ j) :
    ∃ (m : ℕ) (r : ι → ℕ), r i₀ = 0 ∧ (∀ i, r i ≤ m) ∧ (∀ k ≤ m, ∃ i, r i = k) ∧
      (∀ i j, r i ≤ r j ↔ le i j) ∧ m + 1 ≤ Fintype.card ι := by
  classical
  let D : ι → Finset ι := fun i => univ.filter fun j => ¬ le i j
  let d : ι → ℕ := fun i => (D i).card
  have hd : ∀ i j, d i ≤ d j ↔ le i j := by
    intro i j
    constructor
    · intro h
      by_contra hij
      have hji : le j i := (htot i j).resolve_left hij
      have hss : D j ⊂ D i := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun k hk => ?_, fun he => ?_⟩
        · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact fun hik => hk (htrans _ _ _ hji hik)
        · have : j ∈ D i := by simp [D, hij]
          rw [← he] at this
          simp [D, hrefl] at this
      exact absurd (Finset.card_lt_card hss) (not_lt.2 h)
    · intro hij
      apply Finset.card_le_card
      intro k hk
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact fun hjk => hk (htrans _ _ _ hij hjk)
  let V : Finset ℕ := univ.image d
  have hVne : V.Nonempty := ⟨d i₀, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let e := V.orderIsoOfFin rfl
  have hmem : ∀ i, d i ∈ V := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let r : ι → ℕ := fun i => (e.symm ⟨d i, hmem i⟩ : Fin V.card)
  have hr : ∀ i j, r i ≤ r j ↔ le i j := by
    intro i j
    rw [← hd i j]
    show (e.symm ⟨d i, hmem i⟩ : Fin V.card).val ≤ (e.symm ⟨d j, hmem j⟩ : Fin V.card).val ↔ _
    rw [Fin.val_fin_le, e.symm.le_iff_le]
    exact Iff.rfl
  have hcard : 0 < V.card := hVne.card_pos
  have hsurj : ∀ k < V.card, ∃ i, r i = k := by
    intro k hk
    have h1 := (e ⟨k, hk⟩).2
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
    refine ⟨i, ?_⟩
    show (e.symm ⟨d i, hmem i⟩ : Fin V.card).val = k
    have : (⟨d i, hmem i⟩ : V) = e ⟨k, hk⟩ := Subtype.ext hi
    rw [this, OrderIso.symm_apply_apply]
  refine ⟨V.card - 1, r, ?_, fun i => ?_, fun k hk => hsurj k (by omega), hr, ?_⟩
  · obtain ⟨i, hi⟩ := hsurj 0 hcard
    have := (hr i₀ i).2 (hmin i)
    omega
  · have : r i < V.card := (e.symm ⟨d i, hmem i⟩ : Fin V.card).2
    omega
  · have : V.card ≤ Fintype.card ι := Finset.card_image_le
    omega

variable {n : ℕ} {S : OMinimal} {x : ℝ → Point n}

/-- Two positive observations are comparable for growth. -/
theorem Obs.comparable (hT : Tame S x) {φ ψ : ℝ → ℝ} (h : Obs S x φ) (k : Obs S x ψ)
    (hφ : ∀ᶠ s in atTop, 0 < φ s) (hψ : ∀ᶠ s in atTop, 0 < ψ s) :
    φ =O[atTop] ψ ∨ ψ =o[atTop] φ := by
  obtain ⟨L, hL⟩ := (h.div k).limit hT
  rcases eq_or_ne L ⊤ with rfl | hLt
  · right
    have h1 : Tendsto (fun s => φ s / ψ s) atTop atTop := EReal.tendsto_coe_nhds_top_iff.1 hL
    rw [isLittleO_iff_tendsto']
    · refine h1.inv_tendsto_atTop.congr fun s => ?_
      simp
    · filter_upwards [hφ] with s h1 h2 using absurd h2 h1.ne'
  · left
    obtain ⟨c, hc⟩ : ∃ c : ℝ, L < c := EReal.lt_iff_exists_real_btwn.1 (lt_top_iff_ne_top.2 hLt)
      |>.imp fun c hc => hc.1
    have h1 : ∀ᶠ s in atTop, ((φ s / ψ s : ℝ) : EReal) < c := hL.eventually_lt_const hc
    refine IsBigO.of_bound c ?_
    filter_upwards [h1, hφ, hψ] with s h1 h2 h3
    have h4 : φ s / ψ s < c := EReal.coe_lt_coe_iff.1 h1
    rw [Real.norm_of_nonneg h2.le, Real.norm_of_nonneg h3.le]
    exact ((div_lt_iff₀ h3).1 h4).le

/-- The scale functions `a_0 = 1`, `a_i = |λ_{c(i)}|`. -/
def scaleFn (mu : Fin n → ℝ → ℝ) (c : ℕ → Fin n) (i : ℕ) (s : ℝ) : ℝ :=
  if i = 0 then 1 else |mu (c i) s|

theorem scaleFn_zero (mu : Fin n → ℝ → ℝ) (c : ℕ → Fin n) (s : ℝ) : scaleFn mu c 0 s = 1 := by
  simp [scaleFn]

theorem scaleFn_pos {mu : Fin n → ℝ → ℝ} {c : ℕ → Fin n} {i : ℕ} (hi : i ≠ 0) :
    scaleFn mu c i = fun s => |mu (c i) s| := by
  funext s; simp [scaleFn, hi]

theorem obs_scaleFn {mu : Fin n → ℝ → ℝ} (hmu : ∀ a, Obs S x (mu a)) (c : ℕ → Fin n) (i : ℕ) :
    Obs S x (scaleFn mu c i) := by
  by_cases hi : i = 0
  · subst hi
    exact (Obs.const (S := S) (x := x) (1:ℝ)).congr
      (Eventually.of_forall fun s => (scaleFn_zero mu c s).symm)
  · rw [scaleFn_pos hi]; exact (hmu _).abs

/-- The logarithmic derivative of an observation with `1 ≤ a ≤ C e^s` has a limit in `[0,1]`,
the last part of (4.3). -/
theorem logDeriv_limit (hT : Tame S x) {a : ℝ → ℝ} (ha : Obs S x a)
    (h1 : ∀ᶠ s in atTop, 1 ≤ a s) (hexp : a =O[atTop] Real.exp) :
    ∃ χ ∈ Icc (0:ℝ) 1, Tendsto (fun s => deriv a s / a s) atTop (𝓝 χ) := by
  obtain ⟨L, hL⟩ := ((ha.deriv hT).div ha).limit hT
  obtain ⟨C, hC, hCb⟩ := hexp.exists_pos
  -- a common tail
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((ha.differentiableAt hT).and (h1.and hCb.bound))
  have hlog : ∀ s > s₀, HasDerivAt (fun s => Real.log (a s)) (deriv a s / a s) s := fun s hs =>
    ((hs₀ s hs.le).1.hasDerivAt).log (by linarith [(hs₀ s hs.le).2.1])
  have hub : ∀ s ≥ s₀, Real.log (a s) ≤ Real.log C + s := fun s hs => by
    have h2 := (hs₀ s hs).2.2
    rw [Real.norm_of_nonneg (by linarith [(hs₀ s hs).2.1]), Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    have h3 := Real.log_le_log (by linarith [(hs₀ s hs).2.1]) h2
    rwa [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
  have hlb : ∀ s ≥ s₀, 0 ≤ Real.log (a s) := fun s hs => Real.log_nonneg (hs₀ s hs).2.1
  -- mean value estimate on a tail
  have hmv : ∀ c : ℝ, (∀ᶠ s in atTop, c ≤ deriv a s / a s) → c ≤ 1 := by
    intro c hc
    obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hc
    by_contra hcon
    push Not at hcon
    let t₀ := max s₀ s₁ + 1
    have ht₀ : s₀ < t₀ := by have := le_max_left s₀ s₁; simp only [t₀]; linarith
    have ht₁ : s₁ < t₀ := by have := le_max_right s₀ s₁; simp only [t₀]; linarith
    have hinc : ∀ t ≥ t₀, c * (t - t₀) ≤ Real.log (a t) - Real.log (a t₀) := by
      intro t ht
      refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Ici t₀)
        (fun r hr => (hlog r (ht₀.trans_le hr)).continuousAt.continuousWithinAt)
        (fun r hr => (hlog r (ht₀.trans (by simpa using hr))).differentiableAt.differentiableWithinAt)
        (fun r hr => ?_) t₀ (mem_Ici.2 le_rfl) t ht ht
      have hr' : t₀ < r := by simpa using hr
      rw [(hlog r (ht₀.trans hr')).deriv]
      exact hs₁ r (ht₁.trans hr').le
    -- choose a large time
    let K := (Real.log C + t₀ - Real.log (a t₀)) / (c - 1) + 1
    let t := t₀ + max K 0
    have ht : t ≥ t₀ := by simp only [t]; linarith [le_max_right K 0]
    have h2 := hinc t ht
    have h3 := hub t (ht₀.le.trans ht)
    have h4 : (c - 1) * (t - t₀) ≤ Real.log C + t₀ - Real.log (a t₀) := by nlinarith
    have h5 : K ≤ t - t₀ := by simp only [t]; linarith [le_max_left K 0]
    have h6 : (c - 1) * K = Real.log C + t₀ - Real.log (a t₀) + (c - 1) := by
      simp only [K]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left h5 (by linarith : (0:ℝ) ≤ c - 1)]
  have hmv' : ∀ c : ℝ, (∀ᶠ s in atTop, deriv a s / a s ≤ c) → 0 ≤ c := by
    intro c hc
    obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hc
    by_contra hcon
    push Not at hcon
    let t₀ := max s₀ s₁ + 1
    have ht₀ : s₀ < t₀ := by have := le_max_left s₀ s₁; simp only [t₀]; linarith
    have ht₁ : s₁ < t₀ := by have := le_max_right s₀ s₁; simp only [t₀]; linarith
    have hdec : ∀ t ≥ t₀, Real.log (a t) - Real.log (a t₀) ≤ c * (t - t₀) := by
      intro t ht
      refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Ici t₀)
        (fun r hr => (hlog r (ht₀.trans_le hr)).continuousAt.continuousWithinAt)
        (fun r hr => (hlog r (ht₀.trans (by simpa using hr))).differentiableAt.differentiableWithinAt)
        (fun r hr => ?_) t₀ (mem_Ici.2 le_rfl) t ht ht
      have hr' : t₀ < r := by simpa using hr
      rw [(hlog r (ht₀.trans hr')).deriv]
      exact hs₁ r (ht₁.trans hr').le
    let K := Real.log (a t₀) / (-c) + 1
    let t := t₀ + max K 0
    have ht : t ≥ t₀ := by simp only [t]; linarith [le_max_right K 0]
    have h2 := hdec t ht
    have h3 := hlb t (ht₀.le.trans ht)
    have h5 : K ≤ t - t₀ := by simp only [t]; linarith [le_max_left K 0]
    have hc0 : (-c) ≠ 0 := (by linarith : (0:ℝ) < -c).ne'
    have h6 : (-c) * K = Real.log (a t₀) + (-c) := by
      simp only [K]; rw [mul_add, mul_div_cancel₀ _ hc0, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left h5 (by linarith : (0:ℝ) ≤ -c)]
  have hL1 : L ≤ ((1:ℝ) : EReal) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
    have := hmv c ((hL.eventually_const_lt hc2).mono fun s hs => (EReal.coe_lt_coe_iff.1 hs).le)
    exact absurd (EReal.coe_lt_coe_iff.1 hc1) (not_lt.2 this)
  have hL0 : ((0:ℝ) : EReal) ≤ L := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
    have := hmv' c ((hL.eventually_lt_const hc1).mono fun s hs => (EReal.coe_lt_coe_iff.1 hs).le)
    exact absurd (EReal.coe_lt_coe_iff.1 hc2) (not_lt.2 this)
  have hLt : L ≠ ⊤ := fun h => by rw [h] at hL1; exact absurd hL1 (not_le.2 (EReal.coe_lt_top 1))
  have hLb : L ≠ ⊥ := fun h => by rw [h] at hL0; exact absurd hL0 (not_le.2 (EReal.bot_lt_coe 0))
  refine ⟨L.toReal, ⟨?_, ?_⟩, ?_⟩
  · rw [← EReal.coe_toReal hLt hLb] at hL0; exact EReal.coe_le_coe_iff.1 hL0
  · rw [← EReal.coe_toReal hLt hLb] at hL1; exact EReal.coe_le_coe_iff.1 hL1
  · rw [← EReal.tendsto_coe, EReal.coe_toReal hLt hLb]; exact hL

/-- Derivatives of an observation with bounded logarithmic derivative are `O(a)`. -/
theorem iteratedDeriv_isBigO_self (hT : Tame S x) {a : ℝ → ℝ} (ha : Obs S x a)
    (h1 : ∀ᶠ s in atTop, 1 ≤ a s) (hexp : a =O[atTop] Real.exp) (j : ℕ) :
    iteratedDeriv j a =O[atTop] a := by
  obtain ⟨χ, -, hχ⟩ := logDeriv_limit hT ha h1 hexp
  have hψ : Obs S x fun s => deriv a s / a s := (ha.deriv hT).div ha
  -- all derivatives of `a'/a` are bounded
  have hψb : ∀ l, iteratedDeriv l (fun s => deriv a s / a s) =O[atTop] fun _ => (1:ℝ) := by
    intro l
    cases l with
    | zero => simpa using hχ.isBigO_one ℝ
    | succ l => exact (hψ.iteratedDeriv_tendsto_zero hT hχ l).isBigO_one ℝ
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simpa using isBigO_refl a atTop
    | succ j =>
      have e1 : ∀ᶠ s in atTop, iteratedDeriv (j + 1) a s = ∑ l ∈ range (j + 1), (j.choose l : ℝ) *
          iteratedDeriv l (fun s => deriv a s / a s) s * iteratedDeriv (j - l) a s := by
        obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((h1.and (hψ.contDiffAt hT j)).and (ha.contDiffAt hT j))
        filter_upwards [eventually_gt_atTop s₀] with s hs
        have h2 : deriv a =ᶠ[𝓝 s] fun t => (deriv a t / a t) * a t := by
          filter_upwards [Ioi_mem_nhds hs] with t ht
          have : a t ≠ 0 := by have := (hs₀ t (le_of_lt ht)).1.1; positivity
          field_simp
        rw [iteratedDeriv_succ', h2.iteratedDeriv_eq,
          iteratedDeriv_fun_mul (hs₀ s hs.le).1.2 (hs₀ s hs.le).2]
      refine IsBigO.congr' ?_ (EventuallyEq.symm e1) EventuallyEq.rfl
      have h3 : ∀ l ∈ range (j + 1), (fun s => (j.choose l : ℝ) *
          iteratedDeriv l (fun s => deriv a s / a s) s * iteratedDeriv (j - l) a s) =O[atTop] a := by
        intro l hl
        have := ((isBigO_const_const (j.choose l : ℝ) (one_ne_zero (α := ℝ)) atTop).mul (hψb l)).mul
          (ih (j - l) (by omega))
        simpa using this
      refine (IsBigO.sum h3).congr_left fun s => ?_
      simp

/-- **Section 4.1.** The observations `mu a` are grouped into blocks by size. -/
theorem exists_blocks (hn : 0 < n) (hT : Tame S x) {mu : Fin n → ℝ → ℝ}
    (hmu : ∀ a, Obs S x (mu a)) (hexp : ∀ a, mu a =O[atTop] Real.exp) :
    ∃ (m : ℕ) (blk : Fin n → ℕ) (c : ℕ → Fin n) (As : Fin n → ℝ), m ≤ n ∧ (∀ a, blk a ≤ m) ∧
      (∀ i ≤ m, i ≠ 0 → blk (c i) = i ∧ Tendsto (scaleFn mu c i) atTop atTop) ∧
      (∀ i < m, scaleFn mu c i =o[atTop] scaleFn mu c (i + 1)) ∧
      (∀ a j, iteratedDeriv j (mu a) =O[atTop] scaleFn mu c (blk a)) ∧
      (∀ a, Tendsto (fun s => mu a s / scaleFn mu c (blk a) s) atTop (𝓝 (As a))) ∧
      (∀ a, blk a ≠ 0 → As a ≠ 0) ∧
      (∀ a, blk a = 0 ↔ ∃ L : ℝ, Tendsto (mu a) atTop (𝓝 L)) ∧
      (∀ i ≤ m, ∃ χ ∈ Icc (0:ℝ) 1,
        Tendsto (fun s => deriv (scaleFn mu c i) s / scaleFn mu c i s) atTop (𝓝 χ)) := by
  classical
  -- growth functions, all at least one
  let g : Option (Fin n) → ℝ → ℝ := fun o => match o with
    | none => fun _ => 1
    | some a => fun s => max 1 |mu a s|
  have hg1 : ∀ o s, 1 ≤ g o s := fun o s => by
    cases o with
    | none => exact le_rfl
    | some a => exact le_max_left _ _
  have hgpos : ∀ o, ∀ᶠ s in atTop, 0 < g o s := fun o =>
    Eventually.of_forall fun s => lt_of_lt_of_le one_pos (hg1 o s)
  have hgobs : ∀ o, Obs S x (g o) := fun o => by
    cases o with
    | none => exact Obs.const 1
    | some a => exact (Obs.const (1:ℝ)).max (hmu a).abs
  obtain ⟨m, r, hr0, hrm, hsurj, hr, hcard⟩ := exists_rank (fun o o' => g o =O[atTop] g o')
    (fun o => isBigO_refl _ _) (fun _ _ _ h k => h.trans k)
    (fun o o' => ((hgobs o).comparable hT (hgobs o') (hgpos o) (hgpos o')).imp id
      fun h => h.isBigO) none
    (fun o => IsBigO.of_bound 1 (Eventually.of_forall fun s => by
      have h1 := hg1 o s
      rw [Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ g o s)]
      simpa [g] using h1))
  have hmn : m ≤ n := by simpa using hcard
  have hlt : ∀ o o', r o < r o' → g o =o[atTop] g o' := by
    intro o o' h
    refine ((hgobs o').comparable hT (hgobs o) (hgpos o') (hgpos o)).resolve_left fun h1 => ?_
    exact absurd ((hr o' o).2 h1) (by omega)
  -- representatives
  have hrep : ∀ i, ∃ a : Fin n, i ≤ m → i ≠ 0 → r (some a) = i := by
    intro i
    by_cases h : i ≤ m ∧ i ≠ 0
    · obtain ⟨o, ho⟩ := hsurj i h.1
      cases o with
      | none => exact absurd (ho.symm.trans hr0) h.2
      | some a => exact ⟨a, fun _ _ => ho⟩
    · exact ⟨⟨0, hn⟩, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c hc using hrep
  let blk : Fin n → ℕ := fun a => r (some a)
  -- unbounded blocks tend to infinity
  have hinf : ∀ a, blk a ≠ 0 → Tendsto (fun s => |mu a s|) atTop atTop := by
    intro a ha
    obtain ⟨L, hL⟩ := (hmu a).abs.limit hT
    rcases eq_or_ne L ⊤ with rfl | hLt
    · exact EReal.tendsto_coe_nhds_top_iff.1 hL
    · exfalso
      obtain ⟨C, hC⟩ : ∃ c : ℝ, L < c := EReal.lt_iff_exists_real_btwn.1 (lt_top_iff_ne_top.2 hLt)
        |>.imp fun c hc => hc.1
      have h1 : g (some a) =O[atTop] g none := by
        refine IsBigO.of_bound (max 1 C) ?_
        filter_upwards [hL.eventually_lt_const hC] with s hs
        have h2 : |mu a s| < C := EReal.coe_lt_coe_iff.1 hs
        rw [Real.norm_of_nonneg (by linarith [hg1 (some a) s])]
        simpa [g] using max_le_max_left 1 h2.le
      have h2 := (hr (some a) none).2 h1
      rw [hr0] at h2
      exact ha (by simpa [blk] using h2)
  have hgeq : ∀ a, blk a ≠ 0 → g (some a) =ᶠ[atTop] fun s => |mu a s| := by
    intro a ha
    filter_upwards [(hinf a ha).eventually_ge_atTop 1] with s hs using max_eq_right hs
  have hscinf : ∀ i ≤ m, i ≠ 0 → blk (c i) = i ∧ Tendsto (scaleFn mu c i) atTop atTop := by
    intro i hi h0
    have h1 := hc i hi h0
    refine ⟨h1, ?_⟩
    rw [scaleFn_pos h0]
    exact hinf (c i) (by simp only [blk, h1]; exact h0)
  -- scales agree with the growth function of a representative
  have hsceq : ∀ i ≤ m, ∃ o, r o = i ∧ g o =ᶠ[atTop] scaleFn mu c i := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      exact ⟨none, hr0, Eventually.of_forall fun s => (scaleFn_zero mu c s).symm⟩
    · refine ⟨some (c i), hc i hi h0, ?_⟩
      rw [scaleFn_pos h0]
      exact hgeq (c i) (by simp only [blk, hc i hi h0]; exact h0)
  have hsc1 : ∀ i ≤ m, ∀ᶠ s in atTop, 1 ≤ scaleFn mu c i s := by
    intro i hi
    obtain ⟨o, -, ho⟩ := hsceq i hi
    filter_upwards [ho] with s hs using hs ▸ hg1 o s
  have hscexp : ∀ i, scaleFn mu c i =O[atTop] Real.exp := by
    intro i
    by_cases h0 : i = 0
    · subst h0
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 0] with s hs
      rw [scaleFn_zero, one_mul, norm_one, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.one_le_exp hs
    · rw [scaleFn_pos h0]
      exact (hexp (c i)).abs_left
  have hsame : ∀ a, mu a =O[atTop] scaleFn mu c (blk a) := by
    intro a
    obtain ⟨o, ho1, ho2⟩ := hsceq (blk a) (hrm _)
    have h1 : g (some a) =O[atTop] g o := (hr (some a) o).1 (by rw [ho1])
    have h2 : mu a =O[atTop] g (some a) := IsBigO.of_bound 1 (Eventually.of_forall fun s => by
      rw [one_mul, Real.norm_of_nonneg (zero_le_one.trans (hg1 (some a) s))]
      exact le_max_right _ _)
    exact (h2.trans h1).trans ho2.isBigO
  have hquot : ∀ a, ∃ A : ℝ, Tendsto (fun s => mu a s / scaleFn mu c (blk a) s) atTop (𝓝 A) := by
    intro a
    obtain ⟨K, hK, hb⟩ := (hsame a).exists_pos
    refine ((hmu a).div (obs_scaleFn hmu c _)).limit_of_bounded hT (C := K) ?_
    filter_upwards [hb.bound, hsc1 _ (hrm (some a))] with s h1 h2
    have h3 : 0 < scaleFn mu c (blk a) s := lt_of_lt_of_le one_pos h2
    rw [abs_div, abs_of_pos h3, div_le_iff₀ h3]
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg h3.le] at h1
  choose As hAs using hquot
  refine ⟨m, blk, c, As, hmn, fun a => hrm _, hscinf, ?_, ?_, hAs, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨o, ho1, ho2⟩ := hsceq i hi.le
    obtain ⟨o', ho1', ho2'⟩ := hsceq (i + 1) hi
    exact (ho2.symm.isBigO.trans_isLittleO (hlt o o' (by omega))).trans_isBigO ho2'.isBigO
  · -- derivatives: product rule for `mu a = (mu a / a_i) a_i`
    intro a j
    let q : ℝ → ℝ := fun s => mu a s / scaleFn mu c (blk a) s
    have hq : Obs S x q := (hmu a).div (obs_scaleFn hmu c _)
    have hsco := obs_scaleFn hmu c (blk a)
    have hqb : ∀ l, iteratedDeriv l q =O[atTop] fun _ => (1:ℝ) := by
      intro l
      cases l with
      | zero => rw [iteratedDeriv_zero]; exact (hAs a).isBigO_one ℝ
      | succ l => exact (hq.iteratedDeriv_tendsto_zero hT (hAs a) l).isBigO_one ℝ
    have hscb := iteratedDeriv_isBigO_self hT hsco (hsc1 _ (hrm (some a))) (hscexp _)
    have e1 : ∀ᶠ s in atTop, iteratedDeriv j (mu a) s = ∑ l ∈ range (j + 1), (j.choose l : ℝ) *
        iteratedDeriv l q s * iteratedDeriv (j - l) (scaleFn mu c (blk a)) s := by
      obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (((hsc1 _ (hrm (some a))).and (hq.contDiffAt hT j)).and
        (hsco.contDiffAt hT j))
      filter_upwards [eventually_gt_atTop s₀] with s hs
      have h2 : mu a =ᶠ[𝓝 s] fun t => q t * scaleFn mu c (blk a) t := by
        filter_upwards [Ioi_mem_nhds hs] with t ht
        have : scaleFn mu c (blk a) t ≠ 0 := by have := (hs₀ t (le_of_lt ht)).1.1; positivity
        simp only [q]
        field_simp
      rw [h2.iteratedDeriv_eq, iteratedDeriv_fun_mul (hs₀ s hs.le).1.2 (hs₀ s hs.le).2]
    refine IsBigO.congr' ?_ (EventuallyEq.symm e1) EventuallyEq.rfl
    have h3 : ∀ l ∈ range (j + 1), (fun s => (j.choose l : ℝ) *
        iteratedDeriv l q s * iteratedDeriv (j - l) (scaleFn mu c (blk a)) s) =O[atTop]
        scaleFn mu c (blk a) := by
      intro l _
      have := ((isBigO_const_const (j.choose l : ℝ) (one_ne_zero (α := ℝ)) atTop).mul (hqb l)).mul
        (hscb (j - l))
      simpa using this
    refine (IsBigO.sum h3).congr_left fun s => ?_
    simp
  · -- unbounded blocks have nonzero limits
    intro a ha h0
    have h1 : mu a =o[atTop] scaleFn mu c (blk a) := by
      rw [isLittleO_iff_tendsto']
      · simpa [h0] using hAs a
      · filter_upwards [hsc1 _ (hrm (some a))] with s h1 h2
        exact absurd h2 (by positivity)
    obtain ⟨o, ho1, ho2⟩ := hsceq (blk a) (hrm _)
    have h2 : g o =O[atTop] g (some a) := (hr o (some a)).1 (by rw [ho1])
    have h3 : g (some a) =O[atTop] mu a := by
      refine (hgeq a ha).isBigO.trans ?_
      exact (isBigO_refl (mu a) atTop).abs_left
    have h4 : g o =o[atTop] g o := ((h2.trans h3).trans_isLittleO h1).trans_isBigO ho2.symm.isBigO
    have h5 := h4.def (show (0:ℝ) < 1 / 2 by norm_num)
    obtain ⟨s, hs⟩ := h5.exists
    have h6 := hg1 o s
    rw [Real.norm_of_nonneg (by linarith)] at hs
    linarith
  · intro a
    constructor
    · intro ha
      refine ⟨As a, ?_⟩
      have := hAs a
      simpa [ha, scaleFn_zero] using this
    · rintro ⟨L, hL⟩
      by_contra ha
      exact not_tendsto_nhds_of_tendsto_atTop (hinf a ha) _ hL.abs
  · intro i hi
    exact logDeriv_limit hT (obs_scaleFn hmu c i) (hsc1 i hi) (hscexp i)

end LinearFlow
