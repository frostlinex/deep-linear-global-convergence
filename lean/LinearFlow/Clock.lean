module

/-
Audit file.  Interface between the external theorem (Do-Jentzen-Kuckuck, Thm 1.1)
and section 2.1 of the manuscript:
 (1) for a NEGATIVE Euclidean gradient trajectory x of a definable C^1 potential,
     every definable test of (x(t), u(t)), u = 1/(1+t), is eventually constant;
 (2) every definable scalar observation of (x,u) has a limit in the extended reals.
-/
public import DefinableGradient.IncidenceOriginal
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section


open Set Filter Topology WithLp InnerProductSpace
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum DefinableGradient.OMinimal
open scoped RealInnerProductSpace

noncomputable section
namespace Audit

variable {d : ℕ}

/-- projection to the spatial coordinates, as a continuous linear map -/
def spaceL (d : ℕ) : Point (d+1) →L[ℝ] Point d :=
  LinearMap.toContinuousLinearMap
    { toFun := fstCoord d 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- the clock coordinate -/
def clockL (d : ℕ) : Point (d+1) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Formula.last d 1 z 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- pairing (x,u) -/
def pairL (d : ℕ) : (Point d × ℝ) →L[ℝ] Point (d+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => concatenate p.1 (singletonCoord p.2)
      map_add' := by
        intro p q; ext i
        cases i using Fin.addCases with
        | left j => simp [concatenate, singletonCoord, Fin.append_left]
        | right j => simp [concatenate, singletonCoord, Fin.append_right]
      map_smul' := by
        intro c p; ext i
        cases i using Fin.addCases with
        | left j => simp [concatenate, singletonCoord, Fin.append_left]
        | right j => simp [concatenate, singletonCoord, Fin.append_right] }

theorem spaceL_apply (z : Point (d+1)) : spaceL d z = fstCoord d 1 z := rfl
theorem clockL_apply (z : Point (d+1)) : clockL d z = Formula.last d 1 z 0 := rfl
theorem pairL_apply (x : Point d) (u : ℝ) : pairL d (x,u) = concatenate x (singletonCoord u) := rfl

theorem space_pair (x : Point d) (u : ℝ) : spaceL d (concatenate x (singletonCoord u)) = x :=
  fstCoord_concat _ _
theorem clock_pair (x : Point d) (u : ℝ) : clockL d (concatenate x (singletonCoord u)) = u := by
  rw [clockL_apply, last_concat]; rfl

/-- potential whose POSITIVE gradient flow is (x' = -grad F, u' = -u^2) -/
def G (F : Point d → ℝ) (z : Point (d+1)) : ℝ := -F (spaceL d z) - (clockL d z)^3/3

theorem inner_pair (v : Point d) (a : ℝ) (w : Point (d+1)) :
    ⟪concatenate v (singletonCoord a), w⟫ = ⟪v, spaceL d w⟫ + a * clockL d w := by
  simp only [PiLp.inner_apply, spaceL_apply, clockL_apply]
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [concatenate, fstCoord, Fin.append_left]
  · simp [concatenate, Formula.last, singletonCoord, Fin.append_right, mul_comm]

theorem grad_G {F : Point d → ℝ} {z : Point (d+1)} (hF : DifferentiableAt ℝ F (spaceL d z)) :
    gradient (G F) z =
      concatenate (-(gradient F (spaceL d z))) (singletonCoord (-(clockL d z)^2)) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun w => F (spaceL d w))
      ((toDual ℝ (Point d) (gradient F (spaceL d z))).comp (spaceL d)) z :=
    (hF.hasGradientAt.hasFDerivAt).comp z (spaceL d).hasFDerivAt
  have h2 : HasFDerivAt (fun w => (clockL d w)^3/3) (((clockL d z)^2) • clockL d) z := by
    have h3 := (((hasDerivAt_pow 3 (clockL d z)).div_const 3)).comp_hasFDerivAt z (clockL d).hasFDerivAt
    have he : (((3:ℕ):ℝ) * (clockL d z)^(3-1) / 3) = (clockL d z)^2 := by norm_num
    rw [he] at h3
    exact h3
  have h : HasFDerivAt (G F)
      (-((toDual ℝ (Point d) (gradient F (spaceL d z))).comp (spaceL d)) -
        ((clockL d z)^2) • clockL d) z := h1.neg.sub h2
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro w
  show -⟪gradient F (spaceL d z), spaceL d w⟫ - (clockL d z)^2 * clockL d w =
    ⟪concatenate (-(gradient F (spaceL d z))) (singletonCoord (-(clockL d z)^2)), w⟫
  rw [inner_pair, inner_neg_left]
  ring

theorem contDiff_G {B : Set (Point d)} {F : Point d → ℝ} (hF : ContDiffOn ℝ 1 F B) :
    ContDiffOn ℝ 1 (G F) (spaceL d ⁻¹' B) := by
  unfold G
  have h1 : ContDiffOn ℝ 1 (fun z => F (spaceL d z)) (spaceL d ⁻¹' B) :=
    hF.comp (spaceL d).contDiff.contDiffOn (fun _ h => h)
  exact h1.neg.sub (((clockL d).contDiff.pow 3).div_const 3).contDiffOn

theorem def_G (S : OMinimal) (hd : 0 < d) {B : Set (Point d)} {F : Point d → ℝ}
    (hF : S.DefScalar B F) : S.DefScalar (spaceL d ⁻¹' B) (G F) := by
  apply scalar_of_test
  have hx : Tuple (fun t : Point (d+1+1) => fstCoord d 1 (fstCoord (d+1) 1 t)) :=
    (first d 1).lift 1
  have hu : Term (fun t : Point (d+1+1) => Formula.last d 1 (fstCoord (d+1) 1 t) 0) :=
    (second d 1 0).lift 1
  have hw : Term (fun t : Point (d+1+1) => Formula.last (d+1) 1 t 0) := second (d+1) 1 0
  have hy : Term (fun t : Point (d+1+1) =>
      (0 - Formula.last (d+1) 1 t 0) -
        (1/3) * ((Formula.last d 1 (fstCoord (d+1) 1 t) 0)^2 * Formula.last d 1 (fstCoord (d+1) 1 t) 0)) :=
    ((Formula.const 0).sub hw).sub ((Formula.const (1/3)).mul (hu.sq.mul hu))
  apply iff_test (scalar hF (Nat.succ_pos _) hd hx hy)
  intro t
  show _ ↔ fstCoord d 1 (fstCoord (d+1) 1 t) ∈ B ∧ _
  apply and_congr_right
  intro _
  show _ ↔ _ = -F (fstCoord d 1 (fstCoord (d+1) 1 t)) - (Formula.last d 1 (fstCoord (d+1) 1 t) 0)^3/3
  constructor
  · intro h; linarith [h, (pow_succ (Formula.last d 1 (fstCoord (d+1) 1 t) 0) 2)]
  · intro h; rw [h]; ring

/-- a convex subset of the line is decided near +infinity -/
theorem convex_decided {C : Set ℝ} (hC : Convex ℝ C) :
    (∀ᶠ t in atTop, t ∈ C) ∨ (∀ᶠ t in atTop, t ∉ C) := by
  by_cases hb : BddAbove C
  · right
    obtain ⟨M, hM⟩ := hb
    filter_upwards [eventually_gt_atTop M] with t ht hc
    exact absurd (hM hc) (not_le.mpr ht)
  · left
    rw [not_bddAbove_iff] at hb
    obtain ⟨a, ha, _⟩ := hb 0
    filter_upwards [eventually_ge_atTop a] with t ht
    obtain ⟨b, hbC, hbt⟩ := hb t
    exact hC.ordConnected.out ha hbC ⟨ht, hbt.le⟩

theorem union_decided {E : Set ℝ} (h : FiniteConvexUnion E) :
    (∀ᶠ t in atTop, t ∈ E) ∨ (∀ᶠ t in atTop, t ∉ E) := by
  obtain ⟨P, hf, hc, rfl⟩ := h
  by_cases hex : ∃ C ∈ P, ∀ᶠ t in atTop, t ∈ C
  · obtain ⟨C, hP, hC⟩ := hex
    left
    filter_upwards [hC] with t ht
    exact ⟨C, hP, ht⟩
  · right
    have hex : ∀ C ∈ P, ¬ ∀ᶠ t in atTop, t ∈ C := fun C hP h => hex ⟨C, hP, h⟩
    have hall : ∀ C ∈ P, ∀ᶠ t in atTop, t ∉ C := fun C hP =>
      (convex_decided (hc C hP)).resolve_left (fun h => (hex C hP) h)
    have := (eventually_all_finite hf).mpr hall
    filter_upwards [this] with t ht
    rintro ⟨C, hP, hC⟩
    exact ht C hP hC

/-- Section 2.1, first paragraph.  Note the sign: x follows the NEGATIVE gradient. -/
theorem test_decided (S : OMinimal) (hd : 0 < d) {B : Set (Point d)} (hB : IsOpen B)
    {F : Point d → ℝ} (hF : ContDiffOn ℝ 1 F B) (hFd : S.DefScalar B F)
    {x : ℝ → Point d} {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hxB : ∀ t, t₀ ≤ t → x t ∈ B)
    (hode : ∀ t, t₀ ≤ t → HasDerivAt x (-(gradient F (x t))) t)
    {A : Set (Point (d+1))} (hA : S.DefSet A) :
    (∀ᶠ t in atTop, concatenate (x t) (singletonCoord (1+t)⁻¹) ∈ A) ∨
    (∀ᶠ t in atTop, concatenate (x t) (singletonCoord (1+t)⁻¹) ∉ A) := by
  let θ : ℝ → Point (d+1) := fun t => concatenate (x t) (singletonCoord (1+t)⁻¹)
  let V : Set (Point (d+1)) := spaceL d ⁻¹' B
  have hV : IsOpen V := hB.preimage (spaceL d).continuous
  have hBd : S.DefSet B := OMinimal.domain S hFd
  have hVd : S.DefSet V := (first d 1).mem (Nat.succ_pos d) hd hBd
  have hmap : MapsTo θ (Ici t₀) V := fun t ht => by
    show spaceL d (concatenate _ _) ∈ B
    rw [space_pair]; exact hxB t ht
  have hder : ∀ t ∈ Ici t₀, HasDerivAt θ (gradient (G F) (θ t)) t := by
    intro t ht
    have h1t : (1 + t) ≠ 0 := by have : (0:ℝ) ≤ t := ht₀.trans ht; positivity
    have hu : HasDerivAt (fun s : ℝ => (1+s)⁻¹) (-((1+t)⁻¹)^2) t := by
      have h2 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
      have h3 := h2.fun_inv h1t
      have he : (-1 / (1+t)^2 : ℝ) = -((1+t)⁻¹)^2 := by rw [inv_pow, neg_div, one_div]
      rw [he] at h3
      exact h3
    have hp := (pairL d).hasFDerivAt.comp_hasDerivAt t ((hode t ht).prodMk hu)
    have hdiff : DifferentiableAt ℝ F (spaceL d (θ t)) := by
      show DifferentiableAt ℝ F (spaceL d (concatenate _ _))
      rw [space_pair]
      exact (hF.differentiableOn one_ne_zero).differentiableAt (hB.mem_nhds (hxB t ht))
    rw [grad_G hdiff]
    show HasDerivAt θ (concatenate (-(gradient F (spaceL d (concatenate (x t) (singletonCoord (1+t)⁻¹)))))
      (singletonCoord (-(clockL d (concatenate (x t) (singletonCoord (1+t)⁻¹)))^2))) t
    rw [space_pair, clock_pair]
    exact hp
  have hcont : ContinuousOn θ (Ici t₀) := fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have hgradcont : ContinuousOn (fun t => gradient (G F) (θ t)) (Ici t₀) := by
    have hg : ContinuousOn (gradient (G F)) V := by
      have := (contDiff_G hF).continuousOn_fderiv_of_isOpen hV le_rfl
      exact (toDual ℝ (Point (d+1))).symm.continuous.comp_continuousOn this
    exact hg.comp hcont hmap
  have hC1 : ContDiffOn ℝ 1 θ (Ici t₀) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t₀)]
    refine ⟨fun t ht => (hder t ht).differentiableAt.differentiableWithinAt, ?_⟩
    apply hgradcont.congr
    intro t ht
    exact ((hder t ht).hasDerivWithinAt).derivWithin ((uniqueDiffOn_Ici t₀) t ht)
  have key := euclidean_original S ⟨d+1, Nat.succ_pos d⟩ V hV (G F) (contDiff_G hF)
    (def_G S hd hFd) (A ∩ V) inter_subset_right (Test.conj (P := (· ∈ A)) (Q := (· ∈ V)) hA hVd)
    (Ici t₀) (convex_Ici t₀) (by rw [interior_Ici]; exact nonempty_Ioi) θ hC1 hmap
    (fun t ht => (hder t ht).hasDerivWithinAt)
  rcases union_decided key with h | h
  · left
    filter_upwards [h] with t ht
    exact ht.2.1
  · right
    filter_upwards [h, eventually_ge_atTop t₀] with t ht htt hA'
    exact ht ⟨htt, hA', hmap htt⟩

/-- Section 2.1, second paragraph: every definable scalar observation of (x,u)
has a limit in the extended real line. -/
theorem extended_limit (S : OMinimal) (hd : 0 < d) {B : Set (Point d)} (hB : IsOpen B)
    {F : Point d → ℝ} (hF : ContDiffOn ℝ 1 F B) (hFd : S.DefScalar B F)
    {x : ℝ → Point d} {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hxB : ∀ t, t₀ ≤ t → x t ∈ B)
    (hode : ∀ t, t₀ ≤ t → HasDerivAt x (-(gradient F (x t))) t)
    {W : Set (Point (d+1))} {g : Point (d+1) → ℝ} (hg : S.DefScalar W g)
    (hW : ∀ᶠ t in atTop, concatenate (x t) (singletonCoord (1+t)⁻¹) ∈ W) :
    ∃ L : EReal, Tendsto (fun t => ((g (concatenate (x t) (singletonCoord (1+t)⁻¹)) : ℝ) : EReal))
      atTop (𝓝 L) := by
  let φ : ℝ → EReal := fun t => ((g (concatenate (x t) (singletonCoord (1+t)⁻¹)) : ℝ) : EReal)
  have hdec : ∀ c : ℝ, (∀ᶠ t in atTop, φ t < c) ∨ (∀ᶠ t in atTop, ¬ φ t < c) := by
    intro c
    have hset : S.DefSet {z : Point (d+1) | z ∈ W ∧ g z < c} := by
      have h1 := exists_real (S := S) (Nat.succ_pos d)
        (P := fun z r => (z ∈ W ∧ r = g z) ∧ r < c)
        ((scalar hg (Nat.succ_pos _) (Nat.succ_pos d) (first (d+1) 1) (second (d+1) 1 0)).conj
          ((second (d+1) 1 0).lt (Formula.const c) S))
      apply iff_test h1
      intro z
      constructor
      · rintro ⟨r, ⟨hz, rfl⟩, hr⟩; exact ⟨hz, hr⟩
      · rintro ⟨hz, hr⟩; exact ⟨g z, ⟨hz, rfl⟩, hr⟩
    rcases test_decided S hd hB hF hFd ht₀ hxB hode hset with h | h
    · left; filter_upwards [h] with t ht; exact EReal.coe_lt_coe_iff.mpr ht.2
    · right; filter_upwards [h, hW] with t ht hw hlt
      exact ht ⟨hw, EReal.coe_lt_coe_iff.mp hlt⟩
  refine ⟨liminf φ atTop, ?_⟩
  apply tendsto_of_le_liminf_of_limsup_le le_rfl
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  rcases hdec c with h | h
  · have : limsup φ atTop ≤ c := limsup_le_of_le (h := h.mono fun t ht => ht.le)
    exact absurd hc2 (not_lt.mpr this)
  · have : (c : EReal) ≤ liminf φ atTop := le_liminf_of_le (h := h.mono fun t ht => not_lt.mp ht)
    exact absurd hc1 (not_lt.mpr this)

end Audit
