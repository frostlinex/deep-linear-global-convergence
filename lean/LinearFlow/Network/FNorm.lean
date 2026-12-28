module

public import LinearFlow.Network.Chain
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The Frobenius norm
-/

@[expose] public section


open Matrix Filter Topology

noncomputable section
namespace LinearFlow

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

/-- The Frobenius norm. -/
def fn (A : Matrix m n ℝ) : ℝ := √(ip A A)

theorem fn_nonneg (A : Matrix m n ℝ) : 0 ≤ fn A := Real.sqrt_nonneg _

theorem fn_sq (A : Matrix m n ℝ) : fn A ^ 2 = ip A A := Real.sq_sqrt (ip_self_nonneg A)

theorem ip_eq_sum_prod (A B : Matrix m n ℝ) : ip A B = ∑ z : m × n, A z.1 z.2 * B z.1 z.2 := by
  rw [Fintype.sum_prod_type]; rfl

theorem abs_ip_le (A B : Matrix m n ℝ) : |ip A B| ≤ fn A * fn B := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (fn_nonneg _) (fn_nonneg _))
  rw [mul_pow, fn_sq, fn_sq, ip_eq_sum_prod, ip_eq_sum_prod, ip_eq_sum_prod]
  have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n)) (fun z => A z.1 z.2)
    (fun z => B z.1 z.2)
  simpa [sq] using this

theorem fn_smul (r : ℝ) (A : Matrix m n ℝ) : fn (r • A) = |r| * fn A := by
  rw [fn, ip_smul_left, ip_smul_right, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
  rfl

theorem fn_add_le (A B : Matrix m n ℝ) : fn (A + B) ≤ fn A + fn B := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (fn_nonneg _) (fn_nonneg _), ?_⟩
  rw [ip_add_left, ip_add_right, ip_add_right, ip_comm B A, add_sq, fn_sq, fn_sq]
  linarith [le_abs_self (ip A B), abs_ip_le A B]

theorem fn_mul_le (A : Matrix m k ℝ) (B : Matrix k n ℝ) : fn (A * B) ≤ fn A * fn B := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (fn_nonneg _) (fn_nonneg _), ?_⟩
  rw [mul_pow, fn_sq, fn_sq]
  have h1 : ip B B = ∑ j, ∑ l, B l j * B l j := Finset.sum_comm
  rw [h1, ip, ip, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset k) (fun l => A i l) (fun l => B l j)
  simp only [Matrix.mul_apply]
  simpa [sq] using this

theorem fn_mul_le_of_le {A : Matrix m k ℝ} {B : Matrix k n ℝ} {a b : ℝ} (hA : fn A ≤ a) (hB : fn B ≤ b) :
    fn (A * B) ≤ a * b :=
  (fn_mul_le A B).trans (mul_le_mul hA hB (fn_nonneg _) ((fn_nonneg _).trans hA))

theorem fn_unit [DecidableEq m] [DecidableEq n] (a : m) (b : n) :
    fn (vecMulVec (Pi.single a (1:ℝ)) (Pi.single b (1:ℝ))) = 1 := by
  rw [fn, ip_vecMulVec_vecMulVec]
  simp

theorem fn_eq_zero {A : Matrix m n ℝ} (h : fn A = 0) : A = 0 := by
  refine ip_self_eq_zero ?_
  rw [← fn_sq, h]; ring

@[simp] theorem fn_zero : fn (0 : Matrix m n ℝ) = 0 := by simp [fn]

/-- The Frobenius norm is at most the sum of the moduli of the entries. -/
theorem fn_le_sum (A : Matrix m n ℝ) : fn A ≤ ∑ z : m × n, |A z.1 z.2| := by
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  rw [ip_eq_sum_prod]
  have := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (m × n)))
    (f := fun z => |A z.1 z.2|) (fun _ _ => abs_nonneg _)
  simpa [sq] using this

end LinearFlow
