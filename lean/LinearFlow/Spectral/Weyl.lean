module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Ordered eigenvalues: uniqueness and Weyl's inequality

The ordered eigenvalues `λ₁ ≥ … ≥ λ_n` of a symmetric operator on `ℝⁿ` are Mathlib's
`LinearMap.IsSymmetric.eigenvalues`. We show that every ordered orthonormal eigenframe
yields these numbers and that they are `1`-Lipschitz in the operator norm.
-/

@[expose] public section


open Set Module
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The `a`-th ordered eigenvalue (in decreasing order) of a symmetric operator on `ℝⁿ`.
The value is `0` if the operator is not symmetric. -/
def ordEig (T : (E n) →L[ℝ] (E n)) (a : Fin n) : ℝ :=
  open Classical in
  if h : (T : (E n) →ₗ[ℝ] (E n)).IsSymmetric then h.eigenvalues finrank_euclideanSpace_fin a else 0

/-- An ordered orthonormal eigenframe with its eigenvalues. -/
structure IsEigenframe (T : (E n) →L[ℝ] (E n)) (R : Fin n → E n) (c : Fin n → ℝ) : Prop where
  orthonormal : Orthonormal ℝ R
  apply : ∀ a, T (R a) = c a • R a
  antitone : Antitone c

theorem ordEig_eq {T : (E n) →L[ℝ] (E n)} (h : (T : (E n) →ₗ[ℝ] (E n)).IsSymmetric) :
    ordEig T = h.eigenvalues finrank_euclideanSpace_fin := by
  funext a
  exact dite_eq_left h

theorem exists_isEigenframe {T : (E n) →L[ℝ] (E n)} (h : (T : (E n) →ₗ[ℝ] (E n)).IsSymmetric) :
    ∃ R, IsEigenframe T R (ordEig T) := by
  rw [ordEig_eq h]
  exact ⟨h.eigenvectorBasis finrank_euclideanSpace_fin, OrthonormalBasis.orthonormal _,
    fun a => h.apply_eigenvectorBasis finrank_euclideanSpace_fin a,
    h.eigenvalues_antitone finrank_euclideanSpace_fin⟩

/-- An orthonormal family of `n` vectors in `ℝⁿ` as a basis. -/
def frameBasis {R : Fin n → E n} (hR : Orthonormal ℝ R) : OrthonormalBasis (Fin n) ℝ (E n) :=
  OrthonormalBasis.mk hR (by
    rw [top_le_iff]
    exact hR.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp))

@[simp] theorem frameBasis_apply {R : Fin n → E n} (hR : Orthonormal ℝ R) (a : Fin n) :
    frameBasis hR a = R a := by simp [frameBasis]

theorem frame_expand {R : Fin n → E n} (hR : Orthonormal ℝ R) (v : E n) :
    v = ∑ a, ⟪R a, v⟫ • R a := by
  have := (frameBasis hR).sum_repr' v
  simpa using this.symm

theorem frame_norm_sq {R : Fin n → E n} (hR : Orthonormal ℝ R) (v : E n) :
    ‖v‖ ^ 2 = ∑ a, ⟪R a, v⟫ ^ 2 := by
  have := (frameBasis hR).sum_sq_norm_inner_right v
  simpa using this.symm

/-- The quadratic form in an eigenframe. -/
theorem IsEigenframe.quadratic {T : (E n) →L[ℝ] (E n)} {R : Fin n → E n} {c : Fin n → ℝ}
    (h : IsEigenframe T R c) (v : E n) : ⟪v, T v⟫ = ∑ a, c a * ⟪R a, v⟫ ^ 2 := by
  conv_lhs => rw [frame_expand h.orthonormal v]
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_smul_left, inner_sum, Finset.sum_eq_single a]
  · rw [map_smul, h.apply, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      h.orthonormal.1 a]
    simp
    ring
  · intro b _ hb
    rw [map_smul, h.apply, inner_smul_right, inner_smul_right, h.orthonormal.2 (Ne.symm hb)]
    simp
  · simp

/-- For two families of `n` vectors there is a nonzero vector orthogonal to the last
`n - 1 - a` members of the first and to the first `a` members of the second. -/
theorem exists_common_vector (R Q : Fin n → E n) (a : Fin n) : ∃ v : E n, v ≠ 0 ∧ (∀ b, a < b → ⟪R b, v⟫ = 0) ∧ (∀ b, b < a → ⟪Q b, v⟫ = 0) := by
  -- the conditions are `n - 1` linear equations
  let ι := {b : Fin n // a < b} ⊕ {b : Fin n // b < a}
  let L : (E n) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun v => Sum.elim (fun b => ⟪R b, v⟫) (fun b => ⟪Q b, v⟫)
      map_add' := fun v w => by ext (b | b) <;> simp [inner_add_right]
      map_smul' := fun r v => by ext (b | b) <;> simp [inner_smul_right] }
  have hcard : Fintype.card ι < n := by
    have h1 : Fintype.card {b : Fin n // a < b} = n - 1 - a := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun b : Fin n => a < b) = Finset.Ioi a := by ext; simp
      rw [this, Fin.card_Ioi]
    have h2 : Fintype.card {b : Fin n // b < a} = a := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun b : Fin n => b < a) = Finset.Iio a := by ext; simp
      rw [this, Fin.card_Iio]
    have h3 := a.isLt
    rw [Fintype.card_sum, h1, h2]
    omega
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using hcard
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv' : L v = 0 := hv
  refine ⟨v, hv0, fun b hb => ?_, fun b hb => ?_⟩
  · exact congrFun hv' (Sum.inl ⟨b, hb⟩)
  · exact congrFun hv' (Sum.inr ⟨b, hb⟩)

/-- Weyl's inequality for two ordered eigenframes. -/
theorem IsEigenframe.weyl {T T' : (E n) →L[ℝ] (E n)} {R Q : Fin n → E n} {c d : Fin n → ℝ}
    (h : IsEigenframe T R c) (k : IsEigenframe T' Q d) (a : Fin n) : c a ≤ d a + ‖T - T'‖ := by
  obtain ⟨v, hv0, h1, h2⟩ := exists_common_vector R Q a
  have hpos : 0 < ‖v‖ ^ 2 := by positivity
  have h3 : c a * ‖v‖ ^ 2 ≤ ⟪v, T v⟫ := by
    rw [h.quadratic, frame_norm_sq h.orthonormal, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rcases le_or_gt b a with hb | hb
    · exact mul_le_mul_of_nonneg_right (h.antitone hb) (sq_nonneg _)
    · simp [h1 b hb]
  have h4 : ⟪v, T' v⟫ ≤ d a * ‖v‖ ^ 2 := by
    rw [k.quadratic, frame_norm_sq k.orthonormal, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rcases le_or_gt a b with hb | hb
    · exact mul_le_mul_of_nonneg_right (k.antitone hb) (sq_nonneg _)
    · simp [h2 b hb]
  have h5 : ⟪v, T v⟫ - ⟪v, T' v⟫ ≤ ‖T - T'‖ * ‖v‖ ^ 2 := by
    have e : ⟪v, T v⟫ - ⟪v, T' v⟫ = ⟪v, (T - T') v⟫ := by
      rw [← inner_sub_right]; rfl
    rw [e]
    calc ⟪v, (T - T') v⟫ ≤ ‖v‖ * ‖(T - T') v‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖T - T'‖ * ‖v‖) := by gcongr; exact (T - T').le_opNorm v
      _ = ‖T - T'‖ * ‖v‖ ^ 2 := by ring
  have h6 : c a * ‖v‖ ^ 2 ≤ (d a + ‖T - T'‖) * ‖v‖ ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right h6 hpos

/-- The numbers in an ordered eigenframe are the ordered eigenvalues. -/
theorem IsEigenframe.eq_ordEig {T : (E n) →L[ℝ] (E n)} {R : Fin n → E n} {c : Fin n → ℝ}
    (h : IsEigenframe T R c) : c = ordEig T := by
  have hs : (T : (E n) →ₗ[ℝ] (E n)).IsSymmetric := by
    intro v w
    show ⟪T v, w⟫ = ⟪v, T w⟫
    conv_lhs => rw [frame_expand h.orthonormal v, map_sum, sum_inner]
    conv_rhs => rw [frame_expand h.orthonormal w, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul, h.apply, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_smul_right, real_inner_comm v]
    simp
    ring
  obtain ⟨Q, hQ⟩ := exists_isEigenframe hs
  funext a
  apply le_antisymm
  · simpa using h.weyl hQ a
  · simpa using hQ.weyl h a

/-- Weyl's inequality: ordered eigenvalues are `1`-Lipschitz on symmetric operators. -/
theorem abs_ordEig_sub_le {T T' : (E n) →L[ℝ] (E n)}
    (h : (T : (E n) →ₗ[ℝ] (E n)).IsSymmetric) (h' : (T' : (E n) →ₗ[ℝ] (E n)).IsSymmetric)
    (a : Fin n) : |ordEig T a - ordEig T' a| ≤ ‖T - T'‖ := by
  obtain ⟨R, hR⟩ := exists_isEigenframe h
  obtain ⟨Q, hQ⟩ := exists_isEigenframe h'
  have h1 := hR.weyl hQ a
  have h2 := hQ.weyl hR a
  rw [norm_sub_rev] at h2
  rw [abs_le]
  constructor <;> linarith

end LinearFlow
