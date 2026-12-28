module

public import LinearFlow.Flow.Tame
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Germs of definable observations along a tame trajectory

`Obs S x φ` says that for large `s` the value `φ s` is a definable function of the state.
Such germs are closed under definable operations and under `d/ds`, and the real-valued
ones have limits in the extended reals. This is Proposition 2.1 (b) and (c).
-/

@[expose] public section


open Set WithLp Filter Topology
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal

noncomputable section
namespace LinearFlow

variable {n : ℕ} {S : OMinimal} {x : ℝ → Point n}
variable {Y Z : Type*} [Coord Y] [Coord Z]

/-- `φ` agrees for large `s` with a definable function of the state `(x,q)`. -/
def Obs (S : OMinimal) (x : ℝ → Point n) (φ : ℝ → Y) : Prop :=
  ∃ Υ : Point n × ℝ → Y, Dfn S Υ ∧ ∀ᶠ s in atTop, φ s = Υ (state x s)

theorem Obs.congr {φ ψ : ℝ → Y} (h : Obs S x φ) (e : φ =ᶠ[atTop] ψ) : Obs S x ψ := by
  obtain ⟨Υ, hΥ, h1⟩ := h
  exact ⟨Υ, hΥ, by filter_upwards [h1, e] with s h1 h2 using h2 ▸ h1⟩

theorem Obs.of_dfn {Υ : Point n × ℝ → Y} (h : Dfn S Υ) : Obs S x fun s => Υ (state x s) :=
  ⟨Υ, h, Eventually.of_forall fun _ => rfl⟩

theorem Obs.map {g : Y → Z} (hg : Dfn S g) {φ : ℝ → Y} (h : Obs S x φ) :
    Obs S x fun s => g (φ s) := by
  obtain ⟨Υ, hΥ, h1⟩ := h
  exact ⟨fun p => g (Υ p), hg.comp hΥ, by filter_upwards [h1] with s h1 using congrArg g h1⟩

theorem Obs.prodMk {φ : ℝ → Y} {ψ : ℝ → Z} (h : Obs S x φ) (k : Obs S x ψ) :
    Obs S x fun s => (φ s, ψ s) := by
  obtain ⟨Υ, hΥ, h1⟩ := h
  obtain ⟨Ψ, hΨ, k1⟩ := k
  exact ⟨fun p => (Υ p, Ψ p), hΥ.prodMk hΨ, by
    filter_upwards [h1, k1] with s h1 k1 using Prod.ext h1 k1⟩

theorem Obs.pi {m : ℕ} {φ : ℝ → Fin m → Y} (h : ∀ i, Obs S x fun s => φ s i) : Obs S x φ := by
  choose Υ hΥ h1 using h
  exact ⟨fun p i => Υ i p, Dfn.pi hΥ, by
    filter_upwards [eventually_all.2 h1] with s h1 using funext h1⟩

theorem Obs.const (c : Y) : Obs S x fun _ => c := Obs.of_dfn (Υ := fun _ => c) (Dfn.const c)

theorem Obs.clock : Obs S x Real.exp := Obs.of_dfn (Υ := fun p => p.2) Dfn.snd

theorem Obs.position : Obs S x (logTime x) := Obs.of_dfn (Υ := fun p => p.1) Dfn.fst

section arith
variable {φ ψ : ℝ → ℝ}

theorem Obs.add (h : Obs S x φ) (k : Obs S x ψ) : Obs S x fun s => φ s + ψ s :=
  (h.prodMk k).map (g := fun p : ℝ × ℝ => p.1 + p.2) (by fun_prop)

theorem Obs.sub (h : Obs S x φ) (k : Obs S x ψ) : Obs S x fun s => φ s - ψ s :=
  (h.prodMk k).map (g := fun p : ℝ × ℝ => p.1 - p.2) (by fun_prop)

theorem Obs.mul (h : Obs S x φ) (k : Obs S x ψ) : Obs S x fun s => φ s * ψ s :=
  (h.prodMk k).map (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop)

theorem Obs.div (h : Obs S x φ) (k : Obs S x ψ) : Obs S x fun s => φ s / ψ s :=
  (h.prodMk k).map (g := fun p : ℝ × ℝ => p.1 / p.2) (by fun_prop)

theorem Obs.neg (h : Obs S x φ) : Obs S x fun s => - φ s :=
  h.map (g := fun p : ℝ => - p) (by fun_prop)

theorem Obs.abs (h : Obs S x φ) : Obs S x fun s => |φ s| :=
  h.map (g := fun p : ℝ => |p|) (by fun_prop)

theorem Obs.max (h : Obs S x φ) (k : Obs S x ψ) : Obs S x fun s => max (φ s) (ψ s) :=
  (h.prodMk k).map (g := fun p : ℝ × ℝ => Max.max p.1 p.2) (by fun_prop)

theorem Obs.sum {ι : Type*} (t : Finset ι) {f : ι → ℝ → ℝ} (h : ∀ i ∈ t, Obs S x (f i)) :
    Obs S x fun s => ∑ i ∈ t, f i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Obs.const (S := S) (x := x) (0:ℝ)
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end arith

/-! ### Limits -/

/-- Proposition 2.1(a). A definable property of an observation is eventually true or
eventually false. -/
theorem Obs.decided (hT : Tame S x) {φ : ℝ → Y} (h : Obs S x φ) {P : Y → Prop} (hP : DefP S P) :
    (∀ᶠ s in atTop, P (φ s)) ∨ (∀ᶠ s in atTop, ¬ P (φ s)) := by
  obtain ⟨Υ, hΥ, h1⟩ := h
  rcases hT.decided _ (hP.comp hΥ) with h2 | h2
  · left; filter_upwards [h1, h2] with s h1 h2 using h1 ▸ h2
  · right; filter_upwards [h1, h2] with s h1 h2 using h1 ▸ h2

/-- Proposition 2.1(b). Definable observations have limits in the extended real line. -/
theorem Obs.limit (hT : Tame S x) {φ : ℝ → ℝ} (h : Obs S x φ) :
    ∃ L : EReal, Tendsto (fun s => (φ s : EReal)) atTop (𝓝 L) := by
  have hdec : ∀ c : ℝ, (∀ᶠ s in atTop, (φ s : EReal) < c) ∨ (∀ᶠ s in atTop, ¬ (φ s : EReal) < c) := by
    intro c
    simpa only [EReal.coe_lt_coe_iff] using
      h.decided hT (P := fun r : ℝ => r < c) (DefP.lt (by fun_prop) (by fun_prop))
  refine ⟨liminf (fun s => (φ s : EReal)) atTop, ?_⟩
  apply tendsto_of_le_liminf_of_limsup_le le_rfl
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  rcases hdec c with h | h
  · have : limsup (fun s => (φ s : EReal)) atTop ≤ c :=
      limsup_le_of_le (h := h.mono fun t ht => ht.le)
    exact absurd hc2 (not_lt.mpr this)
  · have : (c : EReal) ≤ liminf (fun s => (φ s : EReal)) atTop :=
      le_liminf_of_le (h := h.mono fun t ht => not_lt.mp ht)
    exact absurd hc1 (not_lt.mpr this)

/-- A bounded observation converges. -/
theorem Obs.limit_of_bounded (hT : Tame S x) {φ : ℝ → ℝ} (h : Obs S x φ) {C : ℝ}
    (hC : ∀ᶠ s in atTop, |φ s| ≤ C) : ∃ c : ℝ, Tendsto φ atTop (𝓝 c) := by
  obtain ⟨L, hL⟩ := h.limit hT
  have h1 : L ≤ (C : EReal) := le_of_tendsto hL (by
    filter_upwards [hC] with s hs using EReal.coe_le_coe_iff.2 (le_of_abs_le hs))
  have h2 : ((-C : ℝ) : EReal) ≤ L := ge_of_tendsto hL (by
    filter_upwards [hC] with s hs using EReal.coe_le_coe_iff.2 (neg_le_of_abs_le hs))
  have hb : L ≠ ⊥ := fun hb => by simp [hb] at h2
  have ht : L ≠ ⊤ := fun ht => by simp [ht] at h1
  refine ⟨L.toReal, ?_⟩
  rw [← EReal.tendsto_coe, EReal.coe_toReal ht hb]
  exact hL

/-! ### Derivatives -/

theorem Obs.deriv_aux (hT : Tame S x) {φ : ℝ → ℝ} (h : Obs S x φ) :
    Obs S x (deriv φ) ∧ ∀ᶠ s in atTop, DifferentiableAt ℝ φ s := by
  obtain ⟨Υ, hΥ, h1⟩ := h
  obtain ⟨Υ', hΥ', h2⟩ := hT.deriv Υ hΥ
  have h3 : ∀ᶠ s in atTop, HasDerivAt φ (Υ' (state x s)) s := by
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 h1
    filter_upwards [h2, eventually_gt_atTop s₀] with s h2 hs
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with r hr using hs₀ r (le_of_lt hr)
  exact ⟨⟨Υ', hΥ', h3.mono fun s hs => hs.deriv⟩, h3.mono fun s hs => hs.differentiableAt⟩

theorem Obs.deriv (hT : Tame S x) {φ : ℝ → ℝ} (h : Obs S x φ) : Obs S x (deriv φ) :=
  (h.deriv_aux hT).1

theorem Obs.differentiableAt (hT : Tame S x) {φ : ℝ → ℝ} (h : Obs S x φ) :
    ∀ᶠ s in atTop, DifferentiableAt ℝ φ s := (h.deriv_aux hT).2

theorem Obs.iteratedDeriv (hT : Tame S x) {φ : ℝ → ℝ} (h : Obs S x φ) (j : ℕ) :
    Obs S x (iteratedDeriv j φ) := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv hT

/-- Proposition 2.1(c). For large `s` an observation is as often differentiable as desired. -/
theorem Obs.contDiffAt (hT : Tame S x) {φ : ℝ → ℝ} (h : Obs S x φ) (N : ℕ) :
    ∀ᶠ s in atTop, ContDiffAt ℝ N φ s := by
  have h1 : ∀ j ∈ Finset.range (N + 1), ∀ᶠ s in atTop,
      DifferentiableAt ℝ (_root_.iteratedDeriv j φ) s :=
    fun j _ => (h.iteratedDeriv hT j).differentiableAt hT
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((Finset.eventually_all _).2 h1)
  filter_upwards [eventually_gt_atTop s₀] with s hs
  have hd : ContDiffOn ℝ N φ (Ioi s₀) := by
    apply contDiffOn_of_differentiableOn_deriv
    intro m hm
    have hm' : m ∈ Finset.range (N + 1) := by
      have : m ≤ N := by exact_mod_cast hm
      simpa [Finset.mem_range] using Nat.lt_succ_of_le this
    have : EqOn (iteratedDerivWithin m φ (Ioi s₀)) (_root_.iteratedDeriv m φ) (Ioi s₀) :=
      iteratedDerivWithin_of_isOpen isOpen_Ioi
    refine DifferentiableOn.congr ?_ this
    exact fun r hr => (hs₀ r (le_of_lt hr) m hm').differentiableWithinAt
  exact hd.contDiffAt (Ioi_mem_nhds hs)

/-- Proposition 2.1(c). If an observation converges, its derivative tends to `0`. -/
theorem Obs.deriv_tendsto_zero (hT : Tame S x) {φ : ℝ → ℝ} (h : Obs S x φ) {c : ℝ}
    (hc : Tendsto φ atTop (𝓝 c)) : Tendsto (_root_.deriv φ) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := (h.deriv hT).limit hT
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (h.differentiableAt hT)
  -- mean value theorem on [s, s+1]
  have hmv : ∀ s : ℝ, ∃ ξ, s₀ ≤ s → s ≤ ξ ∧ _root_.deriv φ ξ = φ (s + 1) - φ s := by
    intro s
    by_cases hs : s₀ ≤ s
    · obtain ⟨ξ, hξ, he⟩ := exists_deriv_eq_slope φ (show s < s + 1 by linarith)
        (fun r hr => (hs₀ r (hs.trans hr.1)).continuousAt.continuousWithinAt)
        (fun r hr => (hs₀ r (hs.trans hr.1.le)).differentiableWithinAt)
      exact ⟨ξ, fun _ => ⟨hξ.1.le, by simpa using he⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose ξ hξ using hmv
  have hξt : Tendsto ξ atTop atTop := tendsto_atTop_mono' _
    (by filter_upwards [eventually_ge_atTop s₀] with s hs using (hξ s hs).1) tendsto_id
  have h1 : Tendsto (fun s => ((φ (s + 1) - φ s : ℝ) : EReal)) atTop (𝓝 L) := by
    refine (hL.comp hξt).congr' ?_
    filter_upwards [eventually_ge_atTop s₀] with s hs
    simp only [Function.comp_apply, (hξ s hs).2]
  have h2 : Tendsto (fun s => φ (s + 1) - φ s) atTop (𝓝 0) := by
    simpa using (hc.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub hc
  have h3 : L = ((0 : ℝ) : EReal) := tendsto_nhds_unique h1 (EReal.tendsto_coe.2 h2)
  rw [h3] at hL
  exact EReal.tendsto_coe.1 hL

/-- Proposition 2.1(c), all orders. -/
theorem Obs.iteratedDeriv_tendsto_zero (hT : Tame S x) {φ : ℝ → ℝ} (h : Obs S x φ) {c : ℝ}
    (hc : Tendsto φ atTop (𝓝 c)) (j : ℕ) :
    Tendsto (_root_.iteratedDeriv (j + 1) φ) atTop (𝓝 0) := by
  induction j with
  | zero => simpa [iteratedDeriv_one] using h.deriv_tendsto_zero hT hc
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact (h.iteratedDeriv hT (j + 1)).deriv_tendsto_zero hT ih

end LinearFlow
