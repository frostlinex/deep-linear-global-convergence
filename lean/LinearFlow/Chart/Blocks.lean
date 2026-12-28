module

public import LinearFlow.Defs
public import LinearFlow.Network.Smooth
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Block matrices in the bases of (7.4)

The orthonormal bases of (7.4) are recorded as orthogonal matrices `U` and `V` whose columns are indexed
by `Fin r ⊕ Fin b`. For a product `T` the matrix `Uᵀ T V` has the blocks of (8.3).
-/

@[expose] public section


open Matrix Set

noncomputable section
namespace LinearFlow

section ip
variable {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']

/-- Matrices with orthonormal columns do not change the inner product. -/
theorem ip_orth [DecidableEq m'] [DecidableEq n'] {U : Matrix m m' ℝ} {V : Matrix n n' ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (A B : Matrix m' n' ℝ) :
    ip (U * A * Vᵀ) (U * B * Vᵀ) = ip A B := by
  rw [ip_mul_right, ip_mul_left, Matrix.transpose_transpose]
  have : Uᵀ * (U * B * Vᵀ * V) = B := by
    calc Uᵀ * (U * B * Vᵀ * V) = (Uᵀ * U) * B * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  rw [this]

theorem ip_blocks {a b c e : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype e] (A : Matrix (a ⊕ b) (c ⊕ e) ℝ)
    (B : Matrix (a ⊕ b) (c ⊕ e) ℝ) :
    ip A B = ip A.toBlocks₁₁ B.toBlocks₁₁ + ip A.toBlocks₁₂ B.toBlocks₁₂ + ip A.toBlocks₂₁ B.toBlocks₂₁ +
      ip A.toBlocks₂₂ B.toBlocks₂₂ := by
  simp only [ip, Fintype.sum_sum_type, Finset.sum_add_distrib, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
    Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.of_apply]
  ring

end ip

/-! ### Cayley transforms -/

section cayley
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- `(1 - A)⁻¹ (1 + A)`. -/
def cay (A : Matrix m m ℝ) : Matrix m m ℝ := (1 - A)⁻¹ * (1 + A)

theorem det_one_sub_ne_zero {A : Matrix m m ℝ} (hA : Aᵀ = -A) : (1 - A).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h1 : A *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0; exact h0.symm
  have h2 : v ⬝ᵥ A *ᵥ v = 0 := by
    have e : v ⬝ᵥ A *ᵥ v = -(v ⬝ᵥ A *ᵥ v) := by
      calc v ⬝ᵥ A *ᵥ v = (Aᵀ *ᵥ v) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = _ := by rw [hA, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
    linarith
  rw [h1] at h2
  exact hv (dotProduct_self_eq_zero.1 h2)

theorem det_one_add_ne_zero {A : Matrix m m ℝ} (hA : Aᵀ = -A) : (1 + A).det ≠ 0 := by
  have := det_one_sub_ne_zero (A := -A) (by rw [Matrix.transpose_neg, hA])
  rwa [sub_neg_eq_add] at this

theorem cay_zero : cay (0 : Matrix m m ℝ) = 1 := by simp [cay]

/-- `cay A = 1 + 2 A (1 - A)⁻¹`. -/
theorem cay_eq {A : Matrix m m ℝ} (hA : (1 - A).det ≠ 0) : cay A = 1 + (2 : ℝ) • (A * (1 - A)⁻¹) := by
  have h1 : (1 - A) * (1 - A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA)
  have h2 : (1 - A)⁻¹ * (1 - A) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA)
  have h3 : A * (1 - A)⁻¹ = (1 - A)⁻¹ - 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul] at h1
    rw [eq_sub_iff_add_eq, add_comm]; exact (sub_eq_iff_eq_add.1 h1).symm
  have h4 : (1 - A)⁻¹ * A = (1 - A)⁻¹ - 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one] at h2
    rw [eq_sub_iff_add_eq, add_comm]; exact (sub_eq_iff_eq_add.1 h2).symm
  rw [cay, Matrix.mul_add, Matrix.mul_one, h4, h3, two_smul]; abel

/-- The Cayley transform of a skew matrix is orthogonal. -/
theorem cay_orth {A : Matrix m m ℝ} (hA : Aᵀ = -A) : (cay A)ᵀ * cay A = 1 ∧ cay A * (cay A)ᵀ = 1 := by
  have hd := det_one_sub_ne_zero hA
  have hd' := det_one_add_ne_zero hA
  have h2 : (1 - A)⁻¹ * (1 - A) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd)
  have h1 : (1 - A) * (1 - A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)
  have h3 : (1 + A) * (1 + A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd')
  have h4 : (cay A)ᵀ = (1 - A) * (1 + A)⁻¹ := by
    rw [cay, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_sub,
      Matrix.transpose_one, hA, sub_neg_eq_add, ← sub_eq_add_neg]
  have h5 : cay A * (cay A)ᵀ = 1 := by
    have hcomm : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by noncomm_ring
    calc cay A * (cay A)ᵀ = (1 - A)⁻¹ * ((1 + A) * (1 - A)) * (1 + A)⁻¹ := by
          rw [h4, cay]; simp only [Matrix.mul_assoc]
      _ = ((1 - A)⁻¹ * (1 - A)) * ((1 + A) * (1 + A)⁻¹) := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2, h3, Matrix.one_mul]
  exact ⟨mul_eq_one_comm.1 h5, h5⟩

/-- Cayley transforms intertwine if the generators do. -/
theorem cay_intertwine {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : Aᵀ = -A) (hB : Bᵀ = -B) {M : Matrix m n ℝ}
    (h : A * M = M * B) : (cay A)ᵀ * M * cay B = M := by
  have hd := det_one_sub_ne_zero hA
  have hdB := det_one_sub_ne_zero hB
  have h2 : (1 - A)⁻¹ * (1 - A) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd)
  have h3 : (1 - B) * (1 - B)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdB)
  have h4 : (1 - A) * M = M * (1 - B) := by rw [Matrix.sub_mul, Matrix.mul_sub, h, Matrix.one_mul, Matrix.mul_one]
  have h5 : M * (1 - B)⁻¹ = (1 - A)⁻¹ * M := by
    calc M * (1 - B)⁻¹ = (1 - A)⁻¹ * ((1 - A) * M) * (1 - B)⁻¹ := by
          rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
      _ = (1 - A)⁻¹ * M * ((1 - B) * (1 - B)⁻¹) := by rw [h4]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h3, Matrix.mul_one]
  have h6 : M * (1 + B) = (1 + A) * M := by rw [Matrix.add_mul, Matrix.mul_add, h, Matrix.one_mul, Matrix.mul_one]
  have h7 : M * cay B = cay A * M := by
    rw [cay, ← Matrix.mul_assoc, h5, Matrix.mul_assoc, h6, ← Matrix.mul_assoc]; rfl
  rw [Matrix.mul_assoc, h7, ← Matrix.mul_assoc, (cay_orth hA).1, Matrix.one_mul]

end cayley

end LinearFlow
