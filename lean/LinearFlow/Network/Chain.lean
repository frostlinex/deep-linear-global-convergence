module

public import LinearFlow.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Abel

/-!
# Chains of matrices

The factors of a deep linear network are matrices `A i` from layer `i` to layer `i + 1`, of size
`d (i+1) × d i`. `seg A k l = A (l-1) ⋯ A k` is the product of the factors between layers `k ≤ l`.
The factor `W_{i+1}` of the paper is `A i`.
-/

@[expose] public section


open Matrix

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ}

theorem idPat_self (a : ℕ) : idPat a a = 1 := by
  ext i j
  simp [idPat, Matrix.one_apply, Fin.ext_iff]

theorem seg_self (A : Chain d) (k : ℕ) : seg A k k = 1 := by
  cases k with
  | zero => exact idPat_self _
  | succ k => simp only [seg, ite_true]; exact idPat_self _

theorem seg_succ (A : Chain d) {k l : ℕ} (h : k ≤ l) : seg A k (l + 1) = A l * seg A k l := by
  have : k ≠ l + 1 := by omega
  simp only [seg, this, ite_false]

theorem seg_trans (A : Chain d) {k j l : ℕ} (h1 : k ≤ j) (h2 : j ≤ l) :
    seg A k l = seg A j l * seg A k j := by
  induction l, h2 using Nat.le_induction with
  | base => rw [seg_self, Matrix.one_mul]
  | succ l hjl ih => rw [seg_succ A (h1.trans hjl), seg_succ A hjl, ih, Matrix.mul_assoc]

theorem seg_first (A : Chain d) {k l : ℕ} (h : k < l) : seg A k l = seg A (k + 1) l * A k := by
  rw [seg_trans A (Nat.le_succ k) h, seg_succ A le_rfl, seg_self, Matrix.mul_one]

/-- `seg A k l` depends only on the factors `A i` with `k ≤ i < l`. -/
theorem seg_congr {A A' : Chain d} {k l : ℕ} (h : ∀ i, k ≤ i → i < l → A i = A' i) (hkl : k ≤ l) :
    seg A k l = seg A' k l := by
  induction l, hkl using Nat.le_induction with
  | base => rw [seg_self, seg_self]
  | succ l hkl ih =>
    rw [seg_succ A hkl, seg_succ A' hkl, h l hkl (Nat.lt_succ_self l),
      ih fun i h1 h2 => h i h1 (h2.trans (Nat.lt_succ_self l))]

/-- The chain that is `M` in position `j` and `0` elsewhere. -/
def one (j : ℕ) (M : Matrix (Fin (d (j + 1))) (Fin (d j)) ℝ) : Chain d := Pi.single j M

@[simp] theorem one_same (j : ℕ) (M : Matrix (Fin (d (j + 1))) (Fin (d j)) ℝ) :
    (one j M : Chain d) j = M := by
  simp [one]

theorem one_ne {i j : ℕ} (h : i ≠ j) (M : Matrix (Fin (d (j + 1))) (Fin (d j)) ℝ) :
    (one j M : Chain d) i = 0 := by
  simp [one, Pi.single_eq_of_ne h]

/-- Changing one factor outside a segment does not change the segment. -/
theorem seg_add_one_of_not_mem (A : Chain d) {j k l : ℕ} (hkl : k ≤ l) (hj : j < k ∨ l ≤ j)
    (M : Matrix (Fin (d (j + 1))) (Fin (d j)) ℝ) : seg (A + one j M) k l = seg A k l := by
  refine seg_congr (fun i h1 h2 => ?_) hkl
  have : i ≠ j := by omega
  rw [Pi.add_apply, one_ne this, add_zero]

/-- Changing one factor inside a segment. -/
theorem seg_add_one (A : Chain d) {j k l : ℕ} (hk : k ≤ j) (hl : j < l)
    (M : Matrix (Fin (d (j + 1))) (Fin (d j)) ℝ) :
    seg (A + one j M) k l = seg A k l + seg A (j + 1) l * M * seg A k j := by
  rw [seg_trans (A + one j M) (hk.trans (Nat.le_succ j)) hl, seg_succ _ hk,
    seg_add_one_of_not_mem A hl (Or.inl (Nat.lt_succ_self j)),
    seg_add_one_of_not_mem A hk (Or.inr le_rfl), Pi.add_apply, one_same,
    seg_trans A (hk.trans (Nat.le_succ j)) hl, seg_succ A hk]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]

/-- Changing two factors inside a segment. -/
theorem seg_add_two (A : Chain d) {i j k l : ℕ} (hk : k ≤ i) (hij : i < j) (hl : j < l)
    (M : Matrix (Fin (d (j + 1))) (Fin (d j)) ℝ) (M' : Matrix (Fin (d (i + 1))) (Fin (d i)) ℝ) :
    seg (A + one j M + one i M') k l = seg A k l + seg A (j + 1) l * M * seg A k j +
      seg A (i + 1) l * M' * seg A k i +
      seg A (j + 1) l * M * seg A (i + 1) j * M' * seg A k i := by
  rw [seg_add_one _ hk (hij.trans hl), seg_add_one A (hk.trans hij.le) hl,
    seg_add_one A (Nat.succ_le_of_lt hij) hl, seg_add_one_of_not_mem A hk (Or.inr hij.le)]
  simp only [Matrix.add_mul, Matrix.mul_assoc]
  abel

/-! ### The Frobenius inner product -/

section ip
variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

theorem ip_comm (A B : Matrix m n ℝ) : ip A B = ip B A :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem ip_add_left (A A' B : Matrix m n ℝ) : ip (A + A') B = ip A B + ip A' B := by
  simp only [ip, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem ip_add_right (A B B' : Matrix m n ℝ) : ip A (B + B') = ip A B + ip A B' := by
  rw [ip_comm, ip_add_left, ip_comm B, ip_comm B']

theorem ip_smul_left (r : ℝ) (A B : Matrix m n ℝ) : ip (r • A) B = r * ip A B := by
  simp only [ip, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem ip_smul_right (r : ℝ) (A B : Matrix m n ℝ) : ip A (r • B) = r * ip A B := by
  rw [ip_comm, ip_smul_left, ip_comm]

theorem ip_neg_left (A B : Matrix m n ℝ) : ip (-A) B = -ip A B := by
  rw [← neg_one_smul ℝ A, ip_smul_left]; ring

theorem ip_sub_left (A A' B : Matrix m n ℝ) : ip (A - A') B = ip A B - ip A' B := by
  rw [sub_eq_add_neg, ip_add_left, ip_neg_left]; ring

theorem ip_sub_right (A B B' : Matrix m n ℝ) : ip A (B - B') = ip A B - ip A B' := by
  rw [ip_comm, ip_sub_left, ip_comm B, ip_comm B']

@[simp] theorem ip_zero_left (B : Matrix m n ℝ) : ip 0 B = 0 := by simp [ip]

@[simp] theorem ip_zero_right (A : Matrix m n ℝ) : ip A 0 = 0 := by simp [ip]

theorem ip_self_nonneg (A : Matrix m n ℝ) : 0 ≤ ip A A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem ip_self_eq_zero {A : Matrix m n ℝ} (h : ip A A = 0) : A = 0 := by
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)).1 h i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (A i j)).1 h1 j
    (Finset.mem_univ j)
  simpa using h2

theorem ip_eq_trace (A B : Matrix m n ℝ) : ip A B = Matrix.trace (Aᵀ * B) := by
  simp only [ip, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem ip_transpose (A B : Matrix m n ℝ) : ip Aᵀ Bᵀ = ip A B := Finset.sum_comm

theorem ip_mul_left (A : Matrix m k ℝ) (B : Matrix k n ℝ) (C : Matrix m n ℝ) :
    ip (A * B) C = ip B (Aᵀ * C) := by
  rw [ip_eq_trace, ip_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc]

theorem ip_mul_right (A : Matrix m k ℝ) (B : Matrix k n ℝ) (C : Matrix m n ℝ) :
    ip (A * B) C = ip A (C * Bᵀ) := by
  rw [← ip_transpose, Matrix.transpose_mul, ip_mul_left, Matrix.transpose_transpose,
    ← ip_transpose, Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Pairing with a matrix of rank one. -/
theorem ip_vecMulVec (u : m → ℝ) (v : n → ℝ) (C : Matrix m n ℝ) :
    ip (vecMulVec u v) C = u ⬝ᵥ C *ᵥ v := by
  simp only [ip, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem ip_vecMulVec_vecMulVec (u u' : m → ℝ) (v v' : n → ℝ) :
    ip (vecMulVec u v) (vecMulVec u' v') = (u ⬝ᵥ u') * (v ⬝ᵥ v') := by
  simp only [ip, vecMulVec_apply, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Multiplying a matrix of rank one from both sides. -/
theorem mul_vecMulVec_mul {m' n' : Type*} (A : Matrix m' m ℝ) (u : m → ℝ) (v : n → ℝ)
    (B : Matrix n n' ℝ) : A * vecMulVec u v * B = vecMulVec (A *ᵥ u) (v ᵥ* B) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end ip

end LinearFlow
