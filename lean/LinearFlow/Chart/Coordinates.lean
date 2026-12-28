module

public import LinearFlow.Chart.Residual

/-!
# The residual chain

`zc` is the chain of residual factors, for the network without data matrix (`X = 1`). Its product is
the Schur complement `Q`, and it changes by exactly `B` in position `l` if the factor `A l` is changed
by `p (l+1) E (l+1) B D l p l`, while the other blocks of `T` stay the same.
-/

@[expose] public section


open Matrix

noncomputable section
namespace LinearFlow

variable {d b : ℕ → ℕ} {N : ℕ}

/-- The matrix `D i p(i) E i`. -/
def gm (N : ℕ) (E : ∀ i, Matrix (Fin (d i)) (Fin (b i)) ℝ) (D : ∀ i, Matrix (Fin (b i)) (Fin (d i)) ℝ)
    (A : Chain d) (κ : Matrix (Fin (d 0)) (Fin (d N)) ℝ) (i : ℕ) : Matrix (Fin (b i)) (Fin (b i)) ℝ :=
  D i * prj 1 N A κ i * E i

/-- The residual factors. -/
def zc (N : ℕ) (E : ∀ i, Matrix (Fin (d i)) (Fin (b i)) ℝ) (D : ∀ i, Matrix (Fin (b i)) (Fin (d i)) ℝ)
    (A : Chain d) (κ : Matrix (Fin (d 0)) (Fin (d N)) ℝ) : Chain b := fun i =>
  (gm N E D A κ (i + 1))⁻¹ * (D (i + 1) * prj 1 N A κ (i + 1) * A i * prj 1 N A κ i * E i)

variable {E : ∀ i, Matrix (Fin (d i)) (Fin (b i)) ℝ} {D : ∀ i, Matrix (Fin (b i)) (Fin (d i)) ℝ}
  {A : Chain d} {κ : Matrix (Fin (d 0)) (Fin (d N)) ℝ}

/-- The product of the residual factors. -/
theorem seg_zc (hκ : κ * pre 1 A N * κ = κ)
    (hfull : ∀ i, 1 ≤ i → i < N → prj 1 N A κ i * E i * (gm N E D A κ i)⁻¹ * (D i * prj 1 N A κ i) = prj 1 N A κ i)
    {l : ℕ} (hl : 1 ≤ l) (hlN : l ≤ N) :
    seg (zc N E D A κ) 0 l = (gm N E D A κ l)⁻¹ * (D l * prj 1 N A κ l * seg A 0 l * prj 1 N A κ 0 * E 0) := by
  induction l, hl using Nat.le_induction with
  | base =>
    rw [seg_succ _ le_rfl, seg_self, Matrix.mul_one, seg_succ _ le_rfl, seg_self, Matrix.mul_one]; rfl
  | succ l hl ih =>
    rw [seg_succ _ (Nat.zero_le l), ih (by omega), seg_succ _ (Nat.zero_le l), zc]
    have h1 : prj 1 N A κ (l + 1) * A l * prj 1 N A κ l = prj 1 N A κ (l + 1) * A l := by
      rw [Matrix.mul_assoc, mul_prj (by omega), ← Matrix.mul_assoc, prj_mul_prj hκ hlN]
    calc (gm N E D A κ (l + 1))⁻¹ * (D (l + 1) * prj 1 N A κ (l + 1) * A l * prj 1 N A κ l * E l) *
          ((gm N E D A κ l)⁻¹ * (D l * prj 1 N A κ l * seg A 0 l * prj 1 N A κ 0 * E 0))
        = (gm N E D A κ (l + 1))⁻¹ * (D (l + 1) * (prj 1 N A κ (l + 1) * A l *
            (prj 1 N A κ l * E l * (gm N E D A κ l)⁻¹ * (D l * prj 1 N A κ l))) * (seg A 0 l * prj 1 N A κ 0 * E 0)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hfull l hl (by omega), h1]; simp only [Matrix.mul_assoc]

/-- The change of the residual factors. -/
theorem zc_bump (hκ : κ * pre 1 A N * κ = κ) {l : ℕ} (hl : l < N) (hG : (gm N E D A κ (l + 1)).det ≠ 0)
    (B : Matrix (Fin (b (l + 1))) (Fin (b l)) ℝ) {i : ℕ} (hi : i < N) :
    zc N E D (bump 1 N A κ l (E (l + 1) * B * D l)) κ i = zc N E D A κ i + one l (B * gm N E D A κ l) i := by
  have hp : ∀ j ≤ N, prj 1 N (bump 1 N A κ l (E (l + 1) * B * D l)) κ j = prj 1 N A κ j := fun j hj =>
    prj_bump _ hκ hl hj
  have hg : gm N E D (bump 1 N A κ l (E (l + 1) * B * D l)) κ (i + 1) = gm N E D A κ (i + 1) := by
    rw [gm, gm, hp _ hi]
  rw [zc, zc, hg, hp _ hi, hp _ hi.le]
  by_cases h : i = l
  · subst h
    have hinv : (gm N E D A κ (i + 1))⁻¹ * gm N E D A κ (i + 1) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG)
    have h1 : D (i + 1) * prj 1 N A κ (i + 1) * bump 1 N A κ i (E (i + 1) * B * D i) i * prj 1 N A κ i * E i =
        D (i + 1) * prj 1 N A κ (i + 1) * A i * prj 1 N A κ i * E i +
          gm N E D A κ (i + 1) * (B * gm N E D A κ i) := by
      rw [bump, Pi.add_apply, one_same, gm, gm]
      have e1 := prj_mul_prj (X := 1) (A := A) hκ (show i + 1 ≤ N from hi)
      have e2 := prj_mul_prj (X := 1) (A := A) hκ hi.le
      calc D (i + 1) * prj 1 N A κ (i + 1) * (A i + prj 1 N A κ (i + 1) * (E (i + 1) * B * D i) * prj 1 N A κ i) *
              prj 1 N A κ i * E i
          = D (i + 1) * prj 1 N A κ (i + 1) * A i * prj 1 N A κ i * E i +
              D (i + 1) * (prj 1 N A κ (i + 1) * prj 1 N A κ (i + 1)) * E (i + 1) *
                (B * (D i * (prj 1 N A κ i * prj 1 N A κ i) * E i)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = _ := by rw [e1, e2]
    rw [h1, Matrix.mul_add, ← Matrix.mul_assoc _ (gm N E D A κ (i + 1)), hinv, Matrix.one_mul, one_same]
  · rw [one_ne h, add_zero, bump, Pi.add_apply, one_ne h, add_zero]

/-! ### The frame of the fitted part -/

section frame
variable {r : ℕ} {U : Matrix (Fin (d N)) (Fin r ⊕ Fin (b N)) ℝ} {V : Matrix (Fin (d 0)) (Fin r ⊕ Fin (b 0)) ℝ}

/-- `κ = V₁ T₁₁⁻¹ U₁ᵀ`. -/
def kfr (U : Matrix (Fin (d N)) (Fin r ⊕ Fin (b N)) ℝ) (V : Matrix (Fin (d 0)) (Fin r ⊕ Fin (b 0)) ℝ)
    (T : Matrix (Fin (d N)) (Fin (d 0)) ℝ) : Matrix (Fin (d 0)) (Fin (d N)) ℝ := kap U.toCols₁ᵀ V.toCols₁ T

theorem orth_cols {m n₁ n₂ : Type*} [Fintype m] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    {U : Matrix m (n₁ ⊕ n₂) ℝ} (hU : Uᵀ * U = 1) :
    U.toCols₁ᵀ * U.toCols₁ = 1 ∧ U.toCols₁ᵀ * U.toCols₂ = 0 ∧ U.toCols₂ᵀ * U.toCols₁ = 0 ∧
      U.toCols₂ᵀ * U.toCols₂ = 1 := by
  have h1 : Uᵀ = Matrix.fromRows U.toCols₁ᵀ U.toCols₂ᵀ := by
    conv_lhs => rw [← Matrix.fromCols_toCols U]
    rw [Matrix.transpose_fromCols]
  have h2 : Matrix.fromRows U.toCols₁ᵀ U.toCols₂ᵀ * Matrix.fromCols U.toCols₁ U.toCols₂ = 1 := by
    rw [← h1, Matrix.fromCols_toCols, hU]
  rwa [Matrix.fromRows_mul_fromCols, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at h2

/-- The blocks of `Uᵀ T V`. -/
theorem blocks_eq (T : Matrix (Fin (d N)) (Fin (d 0)) ℝ) : Uᵀ * T * V =
    Matrix.fromBlocks (U.toCols₁ᵀ * T * V.toCols₁) (U.toCols₁ᵀ * T * V.toCols₂)
      (U.toCols₂ᵀ * T * V.toCols₁) (U.toCols₂ᵀ * T * V.toCols₂) := by
  have h1 : Uᵀ = Matrix.fromRows U.toCols₁ᵀ U.toCols₂ᵀ := by
    conv_lhs => rw [← Matrix.fromCols_toCols U]
    rw [Matrix.transpose_fromCols]
  conv_lhs => rw [h1, ← Matrix.fromCols_toCols V, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]

theorem kfr_mul (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (T : Matrix (Fin (d N)) (Fin (d 0)) ℝ) :
    kfr U V T * U.toCols₂ = 0 ∧ V.toCols₂ᵀ * kfr U V T = 0 := by
  constructor
  · rw [kfr, kap, Matrix.mul_assoc, (orth_cols hU).2.1, Matrix.mul_zero]
  · rw [kfr, kap, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (orth_cols hV).2.2.1, Matrix.zero_mul, Matrix.zero_mul]

/-- The Schur complement `Q`. -/
def schur (U : Matrix (Fin (d N)) (Fin r ⊕ Fin (b N)) ℝ) (V : Matrix (Fin (d 0)) (Fin r ⊕ Fin (b 0)) ℝ)
    (T : Matrix (Fin (d N)) (Fin (d 0)) ℝ) : Matrix (Fin (b N)) (Fin (b 0)) ℝ :=
  U.toCols₂ᵀ * T * V.toCols₂ -
    U.toCols₂ᵀ * T * V.toCols₁ * (U.toCols₁ᵀ * T * V.toCols₁)⁻¹ * (U.toCols₁ᵀ * T * V.toCols₂)

/-- The product of the residual factors is the Schur complement. -/
theorem seg_zc_last (hN : 1 ≤ N) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hE0 : E 0 = V.toCols₂) (hEN : E N = U.toCols₂) (hDN : D N = U.toCols₂ᵀ)
    (hκ : kfr U V (seg A 0 N) * pre 1 A N * kfr U V (seg A 0 N) = kfr U V (seg A 0 N))
    (hfull : ∀ i, 1 ≤ i → i < N → prj 1 N A (kfr U V (seg A 0 N)) i * E i * (gm N E D A (kfr U V (seg A 0 N)) i)⁻¹ *
      (D i * prj 1 N A (kfr U V (seg A 0 N)) i) = prj 1 N A (kfr U V (seg A 0 N)) i) :
    seg (zc N E D A (kfr U V (seg A 0 N))) 0 N = schur U V (seg A 0 N) := by
  set T := seg A 0 N with hT
  set κ := kfr U V T with hκdef
  have hpT : pre 1 A N = T := by rw [pre, Matrix.mul_one]
  have h1 : gm N E D A κ N = 1 := by
    rw [gm, hEN, hDN, prj, suf_self, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      (orth_cols hU).2.2.2, Matrix.mul_assoc, Matrix.mul_assoc (pre 1 A N), (kfr_mul hU hV T).1, Matrix.mul_zero,
      Matrix.mul_zero, sub_zero]
  rw [seg_zc hκ hfull hN le_rfl, h1, inv_one, Matrix.one_mul, hE0, hDN, ← hT, prj, prj, suf_self, pre_zero,
    Matrix.mul_one, Matrix.one_mul, hpT]
  have h2 : suf N A 0 = T := rfl
  rw [h2]
  have h3 : (1 - T * κ) * T * (1 - κ * T) = T - T * κ * T := by
    rw [hpT] at hκ
    have e1 : T * κ * T * (κ * T) = T * κ * T := by
      calc T * κ * T * (κ * T) = T * (κ * T * κ) * T := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hκ]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.sub_mul, e1, ← Matrix.mul_assoc]
    abel
  calc U.toCols₂ᵀ * (1 - T * κ) * T * (1 - κ * T) * V.toCols₂
      = U.toCols₂ᵀ * ((1 - T * κ) * T * (1 - κ * T)) * V.toCols₂ := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h3, Matrix.mul_sub, Matrix.sub_mul, schur, hκdef, kfr, kap]; simp only [Matrix.mul_assoc]

end frame

end LinearFlow
