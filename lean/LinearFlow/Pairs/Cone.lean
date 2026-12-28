module

public import LinearFlow.Pairs.Setup
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lemma 5.3: invariance of the cone

The first-exit argument is carried out with right derivatives at the exit time. For the
maximum `p` only the derivative of one index that attains the maximum is needed.
-/

@[expose] public section


open Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {n : ℕ}

/-- Coordinates of block `i` on which `A_i ≥ 0`: the range of `P_i^+`. For `i ≥ 1` the matrix
`A_i` is invertible, so these are the positive eigenvalues. -/
def posSet (blk : Fin n → ℕ) (A : Fin n → ℝ) (i : ℕ) : Set (Fin n) := {a | blk a = i ∧ 0 ≤ A a}

/-- Coordinates of block `i` on which `A_i < 0`: the range of `P_i^-`. -/
def negSet (blk : Fin n → ℕ) (A : Fin n → ℝ) (i : ℕ) : Set (Fin n) := {a | blk a = i ∧ A a < 0}

/-- `|P_i^+ Y_i|`. -/
def posN (blk : Fin n → ℕ) (A : Fin n → ℝ) (i : ℕ) (Y : Point n) : ℝ := ‖coordProj (posSet blk A i) Y‖

/-- `v_i = |P_i^- Y_i|`. -/
def negN (blk : Fin n → ℕ) (A : Fin n → ℝ) (i : ℕ) (Y : Point n) : ℝ := ‖coordProj (negSet blk A i) Y‖

/-- `p = max_i |P_i^+ Y_i|`. -/
def pMax (blk : Fin n → ℕ) (A : Fin n → ℝ) (m : ℕ) (Y : Point n) : ℝ :=
  (Finset.range (m + 1)).sup' ⟨0, by simp⟩ fun i => posN blk A i Y

/-- The cone (5.5): `v_i ≤ κ p` for all `i`. -/
def InCone (blk : Fin n → ℕ) (A : Fin n → ℝ) (m : ℕ) (κ : ℝ) (Y : Point n) : Prop :=
  ∀ i ≤ m, negN blk A i Y ≤ κ * pMax blk A m Y

section
variable {blk : Fin n → ℕ} {A : Fin n → ℝ} {m : ℕ}

theorem posN_le_pMax {i : ℕ} (hi : i ≤ m) (Y : Point n) : posN blk A i Y ≤ pMax blk A m Y :=
  Finset.le_sup' (fun i => posN blk A i Y) (by simp; omega)

theorem exists_pMax (blk : Fin n → ℕ) (A : Fin n → ℝ) (m : ℕ) (Y : Point n) :
    ∃ i ≤ m, pMax blk A m Y = posN blk A i Y := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' (⟨0, by simp⟩ : (Finset.range (m + 1)).Nonempty)
    fun i => posN blk A i Y
  exact ⟨i, by simp at hi; omega, h⟩

theorem pMax_nonneg (Y : Point n) : 0 ≤ pMax blk A m Y :=
  (norm_nonneg _).trans (posN_le_pMax (Nat.zero_le m) Y)

theorem continuous_posN (i : ℕ) : Continuous (posN blk A i) :=
  (coordProj (posSet blk A i)).continuous.norm

theorem continuous_negN (i : ℕ) : Continuous (negN blk A i) :=
  (coordProj (negSet blk A i)).continuous.norm

theorem continuous_pMax : Continuous (pMax blk A m) :=
  Continuous.finset_sup'_apply _ fun i _ => continuous_posN i

/-- The square of the norm is the sum of the squares of all `P_i^± Y_i`. -/
theorem norm_sq_blocks (hblk : ∀ a, blk a ≤ m) (Y : Point n) :
    ‖Y‖ ^ 2 = ∑ i ∈ Finset.range (m + 1), (posN blk A i Y ^ 2 + negN blk A i Y ^ 2) := by
  classical
  have h1 : ∀ I : Set (Fin n), ‖coordProj I Y‖ ^ 2 = ∑ a, if a ∈ I then Y a ^ 2 else 0 := fun I => by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coordProj_apply]
    split_ifs <;> simp
  simp only [posN, negN, h1, ← Finset.sum_add_distrib]
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (blk a)]
  · rcases le_or_gt 0 (A a) with h | h
    · simp [posSet, negSet, h, not_lt.2 h]
    · simp [posSet, negSet, h, not_le.2 h]
  · intro i _ hi
    simp [posSet, negSet, Ne.symm hi]
  · intro h; exact absurd (by simp; have := hblk a; omega) h

/-- Estimate (5.6): `|Y| ≤ C_n p` if `v_i ≤ 2 κ p` for all `i`, where `κ ≤ 1/4`,
`m ≤ n` and `C_n = √(2(n+1))`. -/
theorem norm_le_pMax (hblk : ∀ a, blk a ≤ m) (hmn : m ≤ n) {κ : ℝ} (hκ : κ ≤ 1 / 4)
    {Y : Point n} (h : ∀ i ≤ m, negN blk A i Y ≤ 2 * κ * pMax blk A m Y) :
    ‖Y‖ ≤ √(2 * (n + 1)) * pMax blk A m Y := by
  have hp := pMax_nonneg (blk := blk) (A := A) (m := m) Y
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq_blocks (A := A) hblk Y]
  have h1 : ∀ i ∈ Finset.range (m + 1), posN blk A i Y ^ 2 + negN blk A i Y ^ 2 ≤
      2 * pMax blk A m Y ^ 2 := by
    intro i hi
    have hi' : i ≤ m := by simp at hi; omega
    have h2 := posN_le_pMax (blk := blk) (A := A) hi' Y
    have h3 := h i hi'
    have h4 : 0 ≤ posN blk A i Y := norm_nonneg _
    have h5 : 0 ≤ negN blk A i Y := norm_nonneg _
    have h6 : negN blk A i Y ≤ pMax blk A m Y := by nlinarith
    nlinarith
  calc ∑ i ∈ Finset.range (m + 1), (posN blk A i Y ^ 2 + negN blk A i Y ^ 2)
      ≤ ∑ _i ∈ Finset.range (m + 1), 2 * pMax blk A m Y ^ 2 := Finset.sum_le_sum h1
    _ = (m + 1) * (2 * pMax blk A m Y ^ 2) := by simp
    _ ≤ (n + 1) * (2 * pMax blk A m Y ^ 2) := by
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        gcongr
    _ = _ := by ring

/-- In the cone `p > 0` unless `Y = 0`. -/
theorem InCone.pMax_pos (hblk : ∀ a, blk a ≤ m) (hmn : m ≤ n) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 1 / 4) {Y : Point n} (h : InCone blk A m κ Y) (hY : Y ≠ 0) : 0 < pMax blk A m Y := by
  have hp := pMax_nonneg (blk := blk) (A := A) (m := m) Y
  refine lt_of_le_of_ne hp fun h0 => hY ?_
  have h1 := norm_le_pMax hblk hmn hκ (Y := Y) fun i hi => (h i hi).trans (by nlinarith)
  rw [← h0, mul_zero] at h1
  exact norm_le_zero_iff.1 h1

end

/-! ### Derivatives of the block norms -/

theorem hasDerivWithinAt_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : ℝ → V} {f' : V} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt f f' s t) (h0 : f t ≠ 0) :
    HasDerivWithinAt (fun r => ‖f r‖) (⟪f t, f'⟫ / ‖f t‖) s t := by
  have h1 := h.norm_sq.sqrt (by simpa using h0)
  have h2 : (fun r => ‖f r‖) = fun r => √(‖f r‖ ^ 2) := by
    funext r; rw [Real.sqrt_sq (norm_nonneg _)]
  rw [h2]
  refine h1.congr_deriv ?_
  rw [Real.sqrt_sq (norm_nonneg _)]
  field_simp

/-- A function that is nonpositive with negative right derivative is negative right after. -/
theorem eventually_neg_right {h : ℝ → ℝ} {h' t : ℝ} (hd : HasDerivWithinAt h h' (Ici t) t)
    (h0 : h t ≤ 0) (hneg : h' < 0) : ∀ᶠ r in 𝓝[>] t, h r < 0 := by
  have h1 : HasDerivWithinAt h h' (Ioi t) t := hd.mono Ioi_subset_Ici_self
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h1
  filter_upwards [h2.eventually_lt_const hneg, self_mem_nhdsWithin] with r hr hr'
  have h3 : 0 < r - t := sub_pos.2 hr'
  rw [slope_def_field, div_lt_iff₀ h3, zero_mul] at hr
  linarith

/-- The dynamics (5.4) of the difference of two solutions at one time, with a right derivative. -/
structure PairDyn (blk : Fin n → ℕ) (A : Fin n → ℝ) (m : ℕ) (ε : ℝ) (Y : ℝ → Point n) (s : ℝ) :
    Prop where
  exists_deriv : ∃ Y' : Point n, HasDerivWithinAt Y Y' (Ici s) s ∧ ∃ ab : ℕ → ℝ, ab 0 = 1 ∧
    (∀ i ≤ m, 1 ≤ ab i) ∧
    ∀ i ≤ m, ‖blockPart blk i (Y' - ab i • diagMul A (Y s))‖ ≤ ε * ab i * ‖Y s‖

section
variable {blk : Fin n → ℕ} {A : Fin n → ℝ} {m : ℕ} {g ε κ γ : ℝ}

/-- The derivative of the norm of a part `I` of block `i`, with the error term separated. -/
theorem part_deriv {I : Set (Fin n)} {i : ℕ} (hI : I ⊆ {a | blk a = i}) {Y' y : Point n} {ab : ℝ}
    (hb : ‖blockPart blk i (Y' - ab • diagMul A y)‖ ≤ ε * ab * ‖y‖) :
    |⟪coordProj I y, coordProj I Y'⟫ - ab * ⟪coordProj I y, coordProj I (diagMul A y)⟫| ≤
      ‖coordProj I y‖ * (ε * ab * ‖y‖) := by
  classical
  have h1 : ⟪coordProj I y, coordProj I Y'⟫ - ab * ⟪coordProj I y, coordProj I (diagMul A y)⟫ =
      ⟪coordProj I y, coordProj I (Y' - ab • diagMul A y)⟫ := by
    rw [map_sub, map_smul, inner_sub_right, inner_smul_right]
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have h2 : coordProj I (Y' - ab • diagMul A y) =
      coordProj I (blockPart blk i (Y' - ab • diagMul A y)) := by
    ext a
    rw [coordProj_apply, coordProj_apply, blockPart_apply]
    by_cases ha : a ∈ I
    · have : blk a = i := hI ha
      simp [ha, this]
    · simp [ha]
  rw [h2]
  exact (norm_coordProj_le _ _).trans hb

theorem inner_part_diag (I : Set (Fin n)) (y : Point n) :
    ⟪coordProj I y, coordProj I (diagMul A y)⟫ = ∑ a, A a * (coordProj I y a) ^ 2 := by
  classical
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coordProj_apply, coordProj_apply]
  by_cases ha : a ∈ I
  · simp [ha, diagMul]; ring
  · simp [ha]

theorem norm_sq_part (I : Set (Fin n)) (y : Point n) :
    ‖coordProj I y‖ ^ 2 = ∑ a, (coordProj I y a) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs]

/-- **Lemma 5.3.** If the difference of two different solutions starts in the cone, it stays
in the cone, and `p(s) ≥ e^{-γ(s-s₀)} p(s₀)`. Here `C_n = √(2(n+1))`. -/
theorem cone_invariant {s₀ s₁ : ℝ} {Y : ℝ → Point n} (hblk : ∀ a, blk a ≤ m) (hmn : m ≤ n)
    (hg : 0 < g) (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 4) (hε : 0 < ε)
    (hgap : ∀ a, A a ≠ 0 → g ≤ |A a|) (hinv : ∀ a, blk a ≠ 0 → A a ≠ 0)
    (hεγ : √(2 * (n + 1)) * ε < γ) (hεκ : √(2 * (n + 1)) * ε ≤ g * κ / 3)
    (hc : ContinuousOn Y (Icc s₀ s₁)) (hY0 : ∀ s ∈ Icc s₀ s₁, Y s ≠ 0)
    (hdyn : ∀ s ∈ Ico s₀ s₁, PairDyn blk A m ε Y s) (h0 : InCone blk A m κ (Y s₀)) :
    ∀ s ∈ Icc s₀ s₁, InCone blk A m κ (Y s) ∧
      Real.exp (-γ * (s - s₀)) * pMax blk A m (Y s₀) ≤ pMax blk A m (Y s) := by
  set Cn := √(2 * ((n : ℝ) + 1)) with hCn
  have hCn0 : 0 < Cn := by positivity
  let G : Set ℝ := {s | InCone blk A m κ (Y s) ∧
      Real.exp (-γ * (s - s₀)) * pMax blk A m (Y s₀) ≤ pMax blk A m (Y s)}
  suffices h : Icc s₀ s₁ ⊆ G from fun s hs => h hs
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
  · -- closedness
    have h1 : G ∩ Icc s₀ s₁ = {s ∈ Icc s₀ s₁ | (∀ i ∈ Finset.range (m + 1),
        negN blk A i (Y s) ≤ κ * pMax blk A m (Y s)) ∧
        Real.exp (-γ * (s - s₀)) * pMax blk A m (Y s₀) ≤ pMax blk A m (Y s)} := by
      ext s
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h3, fun i hi => h1 i (by simp at hi; omega), h2⟩
      · rintro ⟨h3, h1, h2⟩
        exact ⟨⟨fun i hi => h1 i (by simp; omega), h2⟩, h3⟩
    rw [h1]
    have hp : ContinuousOn (fun s => pMax blk A m (Y s)) (Icc s₀ s₁) :=
      continuous_pMax.comp_continuousOn hc
    have h2 : IsClosed {s ∈ Icc s₀ s₁ | ∀ i ∈ Finset.range (m + 1),
        negN blk A i (Y s) ≤ κ * pMax blk A m (Y s)} := by
      have : {s ∈ Icc s₀ s₁ | ∀ i ∈ Finset.range (m + 1), negN blk A i (Y s) ≤ κ * pMax blk A m (Y s)} =
          ⋂ i ∈ insert (m + 1) (Finset.range (m + 1)), {s ∈ Icc s₀ s₁ | i ∈ Finset.range (m + 1) →
            negN blk A i (Y s) ≤ κ * pMax blk A m (Y s)} := by
        ext s
        simp only [mem_iInter]
        constructor
        · rintro ⟨h3, h4⟩ i _
          exact ⟨h3, fun hi => h4 i hi⟩
        · intro h3
          exact ⟨(h3 (m + 1) (Finset.mem_insert_self _ _)).1,
            fun i hi => (h3 i (Finset.mem_insert_of_mem hi)).2 hi⟩
      rw [this]
      refine isClosed_biInter fun i _ => ?_
      by_cases hi : i ∈ Finset.range (m + 1)
      · simp only [hi, true_imp_iff]
        exact isClosed_Icc.isClosed_le ((continuous_negN i).comp_continuousOn hc)
          (continuousOn_const.mul hp)
      · simp only [hi, false_imp_iff, and_true]; exact isClosed_Icc
    have h3 : IsClosed {s ∈ Icc s₀ s₁ | Real.exp (-γ * (s - s₀)) * pMax blk A m (Y s₀) ≤
        pMax blk A m (Y s)} :=
      isClosed_Icc.isClosed_le (Continuous.continuousOn (by fun_prop)) hp
    convert h2.inter h3 using 1
    ext s; constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨a, b⟩, ⟨a, c⟩⟩
    · rintro ⟨⟨a, b⟩, ⟨_, c⟩⟩; exact ⟨a, b, c⟩
  · exact ⟨h0, by simp⟩
  · -- the step to the right
    rintro s ⟨⟨hcone, hexp⟩, hs⟩
    have hsI : s ∈ Icc s₀ s₁ := ⟨hs.1, hs.2.le⟩
    obtain ⟨Y', hY', ab, hab0, hab1, hbound⟩ := (hdyn s hs).exists_deriv
    set P := pMax blk A m (Y s) with hP
    have hPpos : 0 < P := hcone.pMax_pos hblk hmn hκ0.le hκ (hY0 s hsI)
    have hYn : ‖Y s‖ ≤ Cn * P := norm_le_pMax hblk hmn hκ fun i hi =>
      (hcone i hi).trans (by nlinarith)
    -- an active index of the maximum
    obtain ⟨i₀, hi₀, hact⟩ := exists_pMax blk A m (Y s)
    let u : ℝ → ℝ := fun r => posN blk A i₀ (Y r)
    have hus : u s = P := hact.symm
    have hu0 : coordProj (posSet blk A i₀) (Y s) ≠ 0 := by
      intro h; have : u s = 0 := by simp [u, posN, h]
      linarith
    have hud : HasDerivWithinAt u (⟪coordProj (posSet blk A i₀) (Y s),
        coordProj (posSet blk A i₀) Y'⟫ / ‖coordProj (posSet blk A i₀) (Y s)‖) (Ici s) s :=
      hasDerivWithinAt_norm ((coordProj _).hasFDerivAt.comp_hasDerivWithinAt s hY') hu0
    set u' := ⟪coordProj (posSet blk A i₀) (Y s), coordProj (posSet blk A i₀) Y'⟫ /
      ‖coordProj (posSet blk A i₀) (Y s)‖ with hu'
    have hnorm : ‖coordProj (posSet blk A i₀) (Y s)‖ = P := hus
    have hu'lb : -(Cn * ε * P) ≤ u' := by
      have h1 := part_deriv (ε := ε) (A := A) (I := posSet blk A i₀) (fun a ha => ha.1) (hbound i₀ hi₀)
      rw [hnorm] at h1
      have h2 : ab i₀ * ⟪coordProj (posSet blk A i₀) (Y s),
          coordProj (posSet blk A i₀) (diagMul A (Y s))⟫ - P * (ε * ab i₀ * ‖Y s‖) ≤
          ⟪coordProj (posSet blk A i₀) (Y s), coordProj (posSet blk A i₀) Y'⟫ := by
        have := (abs_le.1 h1).1; linarith
      rw [hu', hnorm, le_div_iff₀ hPpos]
      refine le_trans ?_ h2
      have hab := hab1 i₀ hi₀
      by_cases hz : i₀ = 0
      · -- block 0: `A_0 ≥ 0` on the range of `P_0^+`
        have h3 : 0 ≤ ⟪coordProj (posSet blk A i₀) (Y s), coordProj (posSet blk A i₀) (diagMul A (Y s))⟫ := by
          classical
          rw [inner_part_diag]
          refine Finset.sum_nonneg fun a _ => ?_
          rw [coordProj_apply]
          split_ifs with ha
          · exact mul_nonneg ha.2 (sq_nonneg _)
          · simp
        have h4 : ab i₀ = 1 := by rw [hz, hab0]
        rw [h4]
        have h5 : P * (ε * 1 * ‖Y s‖) ≤ P * (ε * (Cn * P)) := by
          rw [mul_one]; gcongr
        nlinarith
      · -- blocks `i ≥ 1`: `A_i ≥ g` on the range of `P_i^+`
        have h3 : g * P ^ 2 ≤ ⟪coordProj (posSet blk A i₀) (Y s),
            coordProj (posSet blk A i₀) (diagMul A (Y s))⟫ := by
          classical
          rw [inner_part_diag, ← hnorm, norm_sq_part, Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [coordProj_apply]
          split_ifs with ha
          · have h4 := hgap a (hinv a (by rw [ha.1]; exact hz))
            rw [abs_of_nonneg ha.2] at h4
            exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
          · simp
        have h5 : P * (ε * ab i₀ * ‖Y s‖) ≤ P * (ε * ab i₀ * (Cn * P)) := by gcongr
        have h6 : Cn * ε ≤ g := by nlinarith
        have h7 : ab i₀ * (g * P ^ 2) ≤ ab i₀ * ⟪coordProj (posSet blk A i₀) (Y s),
            coordProj (posSet blk A i₀) (diagMul A (Y s))⟫ :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
        have h8 : 0 ≤ ab i₀ * P ^ 2 * (g - Cn * ε) :=
          mul_nonneg (by positivity) (by linarith)
        have h9 : 0 ≤ Cn * ε * P * P := by positivity
        nlinarith
    have hcontu : ContinuousWithinAt u (Ici s) s := hud.continuousWithinAt
    -- the exponential lower bound persists
    have hE : ∀ᶠ r in 𝓝[>] s, Real.exp (-γ * (r - s₀)) * pMax blk A m (Y s₀) < u r := by
      let E : ℝ → ℝ := fun r => Real.exp (-γ * (r - s₀)) * pMax blk A m (Y s₀)
      have hEd : HasDerivWithinAt E (-γ * E s) (Ici s) s := by
        have h1 : HasDerivAt (fun r => -γ * (r - s₀)) (-γ) s := by
          simpa using ((hasDerivAt_id' s).sub_const s₀).const_mul (-γ)
        have h2 := (h1.exp.mul_const (pMax blk A m (Y s₀))).hasDerivWithinAt (s := Ici s)
        refine h2.congr_deriv ?_
        simp only [E]; ring
      have hEs : E s ≤ P := hexp
      rcases lt_or_eq_of_le hEs with hlt | heq
      · have h1 : ∀ᶠ r in 𝓝[≥] s, E r - u r < 0 := by
          refine (hEd.continuousWithinAt.sub hcontu).eventually_lt_const ?_
          show E s - u s < 0
          rw [hus]; linarith
        filter_upwards [h1.filter_mono (nhdsWithin_mono s Ioi_subset_Ici_self)] with r hr
        simp only [E] at hr; linarith
      · have h1 := eventually_neg_right (hEd.sub hud) (by show E s - u s ≤ 0; rw [hus]; linarith) (by
          rw [heq]; nlinarith)
        filter_upwards [h1] with r hr
        have : E r - u r < 0 := hr
        simp only [E] at this; linarith
    -- every cone inequality persists
    have hcones : ∀ᶠ r in 𝓝[>] s, ∀ i ∈ Finset.range (m + 1), negN blk A i (Y r) ≤ κ * u r := by
      refine (Finset.eventually_all _).2 fun i hi => ?_
      have him : i ≤ m := by simp at hi; omega
      have hYc : ContinuousWithinAt Y (Ici s) s := hY'.continuousWithinAt
      have hvc : ContinuousWithinAt (fun r => negN blk A i (Y r)) (Ici s) s :=
        (continuous_negN i).continuousAt.comp_continuousWithinAt hYc
      rcases lt_or_eq_of_le (hcone i him) with hlt | heq
      · have h1 : ∀ᶠ r in 𝓝[≥] s, negN blk A i (Y r) - κ * u r < 0 := by
          refine (hvc.sub (hcontu.const_mul κ)).eventually_lt_const ?_
          show negN blk A i (Y s) - κ * u s < 0
          rw [hus]; linarith
        filter_upwards [h1.filter_mono (nhdsWithin_mono s Ioi_subset_Ici_self)] with r hr
        linarith
      · -- an active face: strict decrease
        set N := negN blk A i (Y s) with hN
        have hNpos : 0 < N := by rw [heq]; positivity
        have hv0 : coordProj (negSet blk A i) (Y s) ≠ 0 := by
          intro h; have : N = 0 := by simp [hN, negN, h]
          linarith
        have hvd := hasDerivWithinAt_norm
          ((coordProj (negSet blk A i)).hasFDerivAt.comp_hasDerivWithinAt s hY') hv0
        have h1 := part_deriv (ε := ε) (A := A) (I := negSet blk A i) (fun a ha => ha.1) (hbound i him)
        have hnormN : ‖coordProj (negSet blk A i) (Y s)‖ = N := rfl
        rw [hnormN] at h1
        have h3 : ⟪coordProj (negSet blk A i) (Y s), coordProj (negSet blk A i) (diagMul A (Y s))⟫ ≤
            -(g * N ^ 2) := by
          classical
          rw [inner_part_diag, ← hnormN, norm_sq_part, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [coordProj_apply]
          split_ifs with ha
          · have h4 := hgap a ha.2.ne
            rw [abs_of_neg ha.2] at h4
            nlinarith [sq_nonneg (Y s a)]
          · simp
        have hab := hab1 i him
        have h5 : ⟪coordProj (negSet blk A i) (Y s), coordProj (negSet blk A i) Y'⟫ / N ≤
            ab i * (-(g * N) + ε * (Cn * P)) := by
          rw [div_le_iff₀ hNpos]
          have h6 := (abs_le.1 h1).2
          have h7 : N * (ε * ab i * ‖Y s‖) ≤ N * (ε * ab i * (Cn * P)) := by gcongr
          have h8 : ab i * ⟪coordProj (negSet blk A i) (Y s),
              coordProj (negSet blk A i) (diagMul A (Y s))⟫ ≤ ab i * (-(g * N ^ 2)) :=
            mul_le_mul_of_nonneg_left h3 (by linarith)
          nlinarith
        have h6 : ab i * (-(g * N) + ε * (Cn * P)) < -(κ * (Cn * ε * P)) := by
          have e1 : -(g * N) + ε * (Cn * P) = -(P * (g * κ - Cn * ε)) := by rw [heq]; ring
          have e2 : 0 < g * κ - Cn * ε := by nlinarith
          rw [e1]
          have e3 : P * (g * κ - Cn * ε) ≤ ab i * (P * (g * κ - Cn * ε)) :=
            le_mul_of_one_le_left (by positivity) hab
          have e4 : κ * (Cn * ε * P) < P * (g * κ - Cn * ε) := by
            have e5 : κ * (Cn * ε) < g * κ - Cn * ε := by nlinarith
            nlinarith
          linarith
        have h7 := eventually_neg_right (hvd.sub (hud.const_mul κ))
          (by show N - κ * u s ≤ 0; rw [hus, heq]; linarith) (by
            have h8 : κ * -(Cn * ε * P) ≤ κ * u' := mul_le_mul_of_nonneg_left hu'lb hκ0.le
            have h9 : ⟪coordProj (negSet blk A i) (Y s), coordProj (negSet blk A i) Y'⟫ /
              ‖coordProj (negSet blk A i) (Y s)‖ ≤ ab i * (-(g * N) + ε * (Cn * P)) := h5
            show ⟪coordProj (negSet blk A i) (Y s), coordProj (negSet blk A i) Y'⟫ /
              ‖coordProj (negSet blk A i) (Y s)‖ - κ * u' < 0
            linarith)
        filter_upwards [h7] with r hr
        have : negN blk A i (Y r) - κ * u r < 0 := hr
        linarith
    filter_upwards [hE, hcones] with r h1 h2
    have h3 : u r ≤ pMax blk A m (Y r) := posN_le_pMax hi₀ _
    exact ⟨fun i hi => (h2 i (by simp; omega)).trans (mul_le_mul_of_nonneg_left h3 hκ0.le),
      h1.le.trans h3⟩

end

end LinearFlow
