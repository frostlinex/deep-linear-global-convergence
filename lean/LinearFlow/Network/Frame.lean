module

public import LinearFlow.Defs
public import LinearFlow.Network.Chain
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Moving frames for the factors

Let `T = A (N-1) ⋯ A 0 X`. For every `κ` with `κ T κ = κ` the matrices
`p i = 1 - (A (i-1) ⋯ A 0 X) κ (A (N-1) ⋯ A i)` are idempotent and satisfy
`A i * p i = p (i+1) * A i`. They replace the chart of Section 8 of the paper: `p (i+1) * A i * p i`
plays the role of the residual factor `Z_{i+1}` there.

If `κ = ι (C T ι)⁻¹ C` with constant matrices `C`, `ι`, then `κ`, the idempotents `p i` and
`Y - T κ T` do not change if some factor `A l` is changed by `p (l+1) * B * p l`.
-/

@[expose] public section


open Matrix

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ} {p : ℕ}

/-- `A (N-1) ⋯ A i`. -/
def suf (N : ℕ) (A : Chain d) (i : ℕ) : Matrix (Fin (d N)) (Fin (d i)) ℝ := seg A i N

variable {X : Matrix (Fin (d 0)) (Fin p) ℝ} {N : ℕ} {A : Chain d}

theorem pre_zero : pre X A 0 = X := by rw [pre, seg_self, Matrix.one_mul]

theorem pre_succ (i : ℕ) : pre X A (i + 1) = A i * pre X A i := by
  rw [pre, seg_succ A (Nat.zero_le i), Matrix.mul_assoc]; rfl

theorem seg_mul_pre {k l : ℕ} (h : k ≤ l) : seg A k l * pre X A k = pre X A l := by
  rw [pre, pre, ← Matrix.mul_assoc, ← seg_trans A (Nat.zero_le k) h]

theorem suf_self : suf N A N = 1 := seg_self A N

theorem suf_first {i : ℕ} (h : i < N) : suf N A i = suf N A (i + 1) * A i := seg_first A h

theorem suf_mul_seg {k l : ℕ} (h : k ≤ l) (hl : l ≤ N) : suf N A l * seg A k l = suf N A k :=
  (seg_trans A h hl).symm

theorem suf_mul_pre {i : ℕ} (h : i ≤ N) : suf N A i * pre X A i = pre X A N := seg_mul_pre h

/-- The idempotents `p i`. -/
def prj (X : Matrix (Fin (d 0)) (Fin p) ℝ) (N : ℕ) (A : Chain d) (κ : Matrix (Fin p) (Fin (d N)) ℝ)
    (i : ℕ) : Matrix (Fin (d i)) (Fin (d i)) ℝ := 1 - pre X A i * κ * suf N A i

variable {κ : Matrix (Fin p) (Fin (d N)) ℝ}

theorem prj_mul_prj (hκ : κ * pre X A N * κ = κ) {i : ℕ} (h : i ≤ N) :
    prj X N A κ i * prj X N A κ i = prj X N A κ i := by
  have h1 : pre X A i * κ * suf N A i * (pre X A i * κ * suf N A i) = pre X A i * κ * suf N A i := by
    calc pre X A i * κ * suf N A i * (pre X A i * κ * suf N A i)
        = pre X A i * (κ * (suf N A i * pre X A i) * κ) * suf N A i := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [suf_mul_pre h, hκ]
  rw [prj, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1]
  simp

theorem mul_prj {i : ℕ} (h : i < N) : A i * prj X N A κ i = prj X N A κ (i + 1) * A i := by
  rw [prj, prj, Matrix.mul_sub, Matrix.sub_mul, pre_succ, suf_first h]
  simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]

theorem seg_mul_prj {k l : ℕ} (h : k ≤ l) (hl : l ≤ N) :
    seg A k l * prj X N A κ k = prj X N A κ l * seg A k l := by
  rw [prj, prj, Matrix.mul_sub, Matrix.sub_mul, ← seg_mul_pre h, ← suf_mul_seg h hl]
  simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]

/-- `κ (A (N-1) ⋯ A i) p i = 0`. -/
theorem kap_suf_prj (hκ : κ * pre X A N * κ = κ) {i : ℕ} (h : i ≤ N) :
    κ * suf N A i * prj X N A κ i = 0 := by
  rw [prj, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero]
  calc κ * suf N A i = κ * pre X A N * κ * suf N A i := by rw [hκ]
    _ = κ * (suf N A i * pre X A i) * κ * suf N A i := by rw [suf_mul_pre h]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- `p i (A (i-1) ⋯ A 0 X) κ = 0`. -/
theorem prj_pre_kap (hκ : κ * pre X A N * κ = κ) {i : ℕ} (h : i ≤ N) :
    prj X N A κ i * pre X A i * κ = 0 := by
  rw [prj, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero]
  calc pre X A i * κ = pre X A i * (κ * pre X A N * κ) := by rw [hκ]
    _ = pre X A i * (κ * (suf N A i * pre X A i) * κ) := by rw [suf_mul_pre h]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The residual prefix `p i (A (i-1) ⋯ A 0 X)`. -/
def rpre (X : Matrix (Fin (d 0)) (Fin p) ℝ) (N : ℕ) (A : Chain d) (κ : Matrix (Fin p) (Fin (d N)) ℝ)
    (i : ℕ) : Matrix (Fin (d i)) (Fin p) ℝ := prj X N A κ i * pre X A i

/-- The residual suffix `(A (N-1) ⋯ A i) p i`. -/
def rsuf (X : Matrix (Fin (d 0)) (Fin p) ℝ) (N : ℕ) (A : Chain d) (κ : Matrix (Fin p) (Fin (d N)) ℝ)
    (i : ℕ) : Matrix (Fin (d N)) (Fin (d i)) ℝ := suf N A i * prj X N A κ i

/-- The residual segment `p l (A (l-1) ⋯ A k) p k`. -/
def rseg (X : Matrix (Fin (d 0)) (Fin p) ℝ) (N : ℕ) (A : Chain d) (κ : Matrix (Fin p) (Fin (d N)) ℝ)
    (k l : ℕ) : Matrix (Fin (d l)) (Fin (d k)) ℝ := prj X N A κ l * seg A k l * prj X N A κ k

theorem rseg_eq_left (hκ : κ * pre X A N * κ = κ) {k l : ℕ} (h : k ≤ l) (hl : l ≤ N) :
    rseg X N A κ k l = prj X N A κ l * seg A k l := by
  rw [rseg, Matrix.mul_assoc, seg_mul_prj h hl, ← Matrix.mul_assoc, prj_mul_prj hκ hl]

theorem rseg_eq_right (hκ : κ * pre X A N * κ = κ) {k l : ℕ} (h : k ≤ l) (hl : l ≤ N) :
    rseg X N A κ k l = seg A k l * prj X N A κ k := by
  rw [rseg_eq_left hκ h hl, seg_mul_prj h hl]

theorem rseg_self (hκ : κ * pre X A N * κ = κ) {k : ℕ} (h : k ≤ N) :
    rseg X N A κ k k = prj X N A κ k := by
  rw [rseg_eq_left hκ le_rfl h, seg_self, Matrix.mul_one]

/-- Residual prefixes are carried by the residual segments. -/
theorem rseg_mul_rpre (hκ : κ * pre X A N * κ = κ) {k l : ℕ} (h : k ≤ l) (hl : l ≤ N) :
    rseg X N A κ k l * rpre X N A κ k = rpre X N A κ l := by
  rw [rseg_eq_right hκ h hl, rpre, rpre, ← Matrix.mul_assoc, Matrix.mul_assoc (seg A k l),
    prj_mul_prj hκ (h.trans hl), seg_mul_prj h hl, Matrix.mul_assoc, seg_mul_pre h]

theorem rsuf_mul_rseg (hκ : κ * pre X A N * κ = κ) {k l : ℕ} (h : k ≤ l) (hl : l ≤ N) :
    rsuf X N A κ l * rseg X N A κ k l = rsuf X N A κ k := by
  rw [rseg_eq_left hκ h hl, rsuf, rsuf, ← Matrix.mul_assoc, Matrix.mul_assoc (suf N A l),
    prj_mul_prj hκ hl, Matrix.mul_assoc, ← seg_mul_prj h hl, ← Matrix.mul_assoc, suf_mul_seg h hl]

theorem rsuf_eq {i : ℕ} (h : i ≤ N) : rsuf X N A κ i = prj X N A κ N * suf N A i :=
  seg_mul_prj h le_rfl

/-- The residual product `T - T κ T`, in terms of any layer. -/
theorem rsuf_mul_rpre (hκ : κ * pre X A N * κ = κ) {i : ℕ} (h : i ≤ N) :
    rsuf X N A κ i * rpre X N A κ i = pre X A N - pre X A N * κ * pre X A N := by
  have h1 : rsuf X N A κ i * rpre X N A κ i = suf N A i * prj X N A κ i * pre X A i := by
    rw [rsuf, rpre, ← Matrix.mul_assoc, Matrix.mul_assoc (suf N A i), prj_mul_prj hκ h]
  rw [h1, prj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, suf_mul_pre h]
  congr 1
  calc suf N A i * (pre X A i * κ * suf N A i) * pre X A i
      = (suf N A i * pre X A i) * κ * (suf N A i * pre X A i) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [suf_mul_pre h]

theorem prj_mul_rpre (hκ : κ * pre X A N * κ = κ) {i : ℕ} (h : i ≤ N) :
    prj X N A κ i * rpre X N A κ i = rpre X N A κ i := by
  rw [rpre, ← Matrix.mul_assoc, prj_mul_prj hκ h]

theorem rsuf_mul_prj (hκ : κ * pre X A N * κ = κ) {i : ℕ} (h : i ≤ N) :
    rsuf X N A κ i * prj X N A κ i = rsuf X N A κ i := by
  rw [rsuf, Matrix.mul_assoc, prj_mul_prj hκ h]

theorem mul_rpre {i : ℕ} (h : i < N) : A i * rpre X N A κ i = rpre X N A κ (i + 1) := by
  rw [rpre, rpre, ← Matrix.mul_assoc, mul_prj h, Matrix.mul_assoc, pre_succ]

theorem rsuf_mul {i : ℕ} (h : i < N) : rsuf X N A κ (i + 1) * A i = rsuf X N A κ i := by
  rw [rsuf, rsuf, Matrix.mul_assoc, ← mul_prj h, ← Matrix.mul_assoc, ← suf_first h]

/-! ### Frames given by constant matrices -/

/-- `κ = ι (C T ι)⁻¹ C`. -/
def kap {r q : ℕ} (C : Matrix (Fin r) (Fin q) ℝ) (ι : Matrix (Fin p) (Fin r) ℝ)
    (T : Matrix (Fin q) (Fin p) ℝ) : Matrix (Fin p) (Fin q) ℝ := ι * (C * T * ι)⁻¹ * C

variable {r q : ℕ} {C : Matrix (Fin r) (Fin q) ℝ} {ι : Matrix (Fin p) (Fin r) ℝ}
  {T T' : Matrix (Fin q) (Fin p) ℝ}

theorem mul_kap (h : (C * T * ι).det ≠ 0) : C * T * kap C ι T = C := by
  have h1 : (C * T * ι) * (C * T * ι)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h)
  calc C * T * kap C ι T = (C * T * ι) * (C * T * ι)⁻¹ * C := by
        rw [kap]; simp only [Matrix.mul_assoc]
    _ = C := by rw [h1, Matrix.one_mul]

theorem kap_mul (h : (C * T * ι).det ≠ 0) : kap C ι T * T * ι = ι := by
  have h1 : (C * T * ι)⁻¹ * (C * T * ι) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h)
  calc kap C ι T * T * ι = ι * ((C * T * ι)⁻¹ * (C * T * ι)) := by
        rw [kap]; simp only [Matrix.mul_assoc]
    _ = ι := by rw [h1, Matrix.mul_one]

theorem kap_mul_kap (h : (C * T * ι).det ≠ 0) : kap C ι T * T * kap C ι T = kap C ι T := by
  calc kap C ι T * T * kap C ι T = ι * (C * T * ι)⁻¹ * (C * T * kap C ι T) := by
        rw [kap]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_kap h]; rfl

/-- `κ` depends only on `C T ι`. If `κ T' = κ T`, it does not change. -/
theorem kap_congr (h : (C * T * ι).det ≠ 0) (h1 : kap C ι T * T' = kap C ι T * T) :
    C * T' * ι = C * T * ι ∧ kap C ι T' = kap C ι T := by
  have h2 : C * T' * ι = C * T * ι := by
    calc C * T' * ι = C * T * kap C ι T * T' * ι := by rw [mul_kap h]
      _ = C * T * (kap C ι T * T') * ι := by simp only [Matrix.mul_assoc]
      _ = C * T * kap C ι T * T * ι := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_kap h]
  exact ⟨h2, by rw [kap, h2]; rfl⟩

/-! ### Changing one factor by `p (l+1) * B * p l` -/

section change
variable {l : ℕ} (B : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ)

/-- The chain with the factor `A l` replaced by `A l + p (l+1) * B * p l`. -/
def bump (X : Matrix (Fin (d 0)) (Fin p) ℝ) (N : ℕ) (A : Chain d) (κ : Matrix (Fin p) (Fin (d N)) ℝ)
    (l : ℕ) (B : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) : Chain d :=
  A + one l (prj X N A κ (l + 1) * B * prj X N A κ l)

theorem pre_bump_of_le {j : ℕ} (hj : j ≤ l) : pre X (bump X N A κ l B) j = pre X A j := by
  rw [pre, bump, seg_add_one_of_not_mem A (Nat.zero_le j) (Or.inr hj)]; rfl

theorem suf_bump_of_lt {j : ℕ} (hj : l < j) (hjN : j ≤ N) :
    suf N (bump X N A κ l B) j = suf N A j := by
  rw [suf, bump, seg_add_one_of_not_mem A hjN (Or.inl hj)]; rfl

theorem pre_bump_succ : pre X (bump X N A κ l B) (l + 1) =
    pre X A (l + 1) + prj X N A κ (l + 1) * B * rpre X N A κ l := by
  rw [pre_succ, pre_bump_of_le B le_rfl, bump, Pi.add_apply, one_same, Matrix.add_mul, ← pre_succ,
    rpre]
  simp only [Matrix.mul_assoc]

theorem suf_bump_self (hl : l < N) : suf N (bump X N A κ l B) l =
    suf N A l + rsuf X N A κ (l + 1) * B * prj X N A κ l := by
  rw [suf_first hl, suf_bump_of_lt B (Nat.lt_succ_self l) hl, bump, Pi.add_apply, one_same,
    Matrix.mul_add, ← suf_first hl, rsuf]
  simp only [Matrix.mul_assoc]

theorem pre_bump_mul (hκ : κ * pre X A N * κ = κ) (hl : l < N) (j : ℕ) :
    pre X (bump X N A κ l B) j * κ = pre X A j * κ := by
  rcases le_or_gt j l with hj | hj
  · rw [pre_bump_of_le B hj]
  · have h1 : prj X N A κ l * seg A 0 l * X * κ = 0 := by
      have := prj_pre_kap (X := X) (A := A) hκ hl.le
      rwa [pre, ← Matrix.mul_assoc] at this
    rw [pre, bump, seg_add_one A (Nat.zero_le l) hj, Matrix.add_mul, Matrix.add_mul]
    have h2 : seg A (l + 1) j * (prj X N A κ (l + 1) * B * prj X N A κ l) * seg A 0 l * X * κ =
        seg A (l + 1) j * (prj X N A κ (l + 1) * B) * (prj X N A κ l * seg A 0 l * X * κ) := by
      simp only [Matrix.mul_assoc]
    rw [h2, h1, Matrix.mul_zero, add_zero]; rfl

theorem kap_mul_suf_bump (hκ : κ * pre X A N * κ = κ) (hl : l < N) {j : ℕ} (hjN : j ≤ N) :
    κ * suf N (bump X N A κ l B) j = κ * suf N A j := by
  rcases le_or_gt j l with hj | hj
  · have h1 := kap_suf_prj (X := X) (A := A) hκ (Nat.succ_le_of_lt hl)
    rw [suf, bump, seg_add_one A hj hl, Matrix.mul_add]
    have h2 : κ * (seg A (l + 1) N * (prj X N A κ (l + 1) * B * prj X N A κ l) * seg A j l) =
        κ * suf N A (l + 1) * prj X N A κ (l + 1) * (B * prj X N A κ l * seg A j l) := by
      rw [suf]; simp only [Matrix.mul_assoc]
    rw [h2, h1, Matrix.zero_mul, add_zero]; rfl
  · rw [suf_bump_of_lt B hj hjN]

theorem kap_mul_pre_bump (hκ : κ * pre X A N * κ = κ) (hl : l < N) :
    κ * pre X (bump X N A κ l B) N = κ * pre X A N := by
  have h := kap_mul_suf_bump (X := X) (A := A) B hκ hl (Nat.zero_le N)
  rw [pre, pre, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * X) h

/-- The idempotents do not change. -/
theorem prj_bump (hκ : κ * pre X A N * κ = κ) (hl : l < N) {j : ℕ} (hjN : j ≤ N) :
    prj X N (bump X N A κ l B) κ j = prj X N A κ j := by
  rw [prj, prj, pre_bump_mul B hκ hl, Matrix.mul_assoc, kap_mul_suf_bump B hκ hl hjN,
    ← Matrix.mul_assoc]

/-- `T κ T` does not change. -/
theorem fit_bump (hκ : κ * pre X A N * κ = κ) (hl : l < N) :
    pre X (bump X N A κ l B) N * κ * pre X (bump X N A κ l B) N = pre X A N * κ * pre X A N := by
  rw [pre_bump_mul B hκ hl, Matrix.mul_assoc, kap_mul_pre_bump B hκ hl, ← Matrix.mul_assoc]

end change

end LinearFlow
