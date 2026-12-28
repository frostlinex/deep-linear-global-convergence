module

public import LinearFlow.Network.Frame

/-!
# The interior product at a critical point (Lemma 9.1)

`gg i` and `ff j` are the functions that will vanish at the limit point; they play the role of
the prefixes `P_i` and the suffixes `S_j` of Section 9.4 of the paper. `sv` is the second
variation of the loss when two factors change.
-/

@[expose] public section


open Matrix

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ} {p : ℕ}

section rankone
variable {m n k l a b : Type*} [Fintype m] [Fintype n] [Fintype k] [Fintype l] [Fintype a] [Fintype b]

/-- Pairing with a product that contains two matrices of rank one. -/
theorem ip_two (R : Matrix m n ℝ) (P : Matrix m k ℝ) (u : k → ℝ) (v : a → ℝ) (M : Matrix a b ℝ)
    (x : b → ℝ) (s : l → ℝ) (Q : Matrix l n ℝ) :
    ip R (P * vecMulVec u v * M * vecMulVec x s * Q) =
      (v ⬝ᵥ M *ᵥ x) * (u ⬝ᵥ (Pᵀ * R * Qᵀ) *ᵥ s) := by
  have h1 : P * vecMulVec u v * M * vecMulVec x s * Q =
      (v ⬝ᵥ M *ᵥ x) • vecMulVec (P *ᵥ u) (s ᵥ* Q) := by
    rw [mul_vecMulVec_mul, mul_vecMulVec_mul, vecMulVec_mulVec, op_smul_eq_smul,
      ← dotProduct_mulVec, smul_vecMulVec]
  rw [h1, ip_smul_right, ip_comm, ip_vecMulVec]
  congr 1
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, mulVec_transpose]

end rankone

section
variable (X : Matrix (Fin (d 0)) (Fin p) ℝ) (N : ℕ) (Y : Matrix (Fin (d N)) (Fin p) ℝ) (A : Chain d)
  (κ : Matrix (Fin p) (Fin (d N)) ℝ)

/-- The residual target `Y - T κ T`. -/
def rtar : Matrix (Fin (d N)) (Fin p) ℝ := Y - pre X A N * κ * pre X A N

/-- The prefix functions `p i (A (i-1) ⋯ A 0 X) Rᵀ p N`. -/
def gg (i : ℕ) : Matrix (Fin (d i)) (Fin (d N)) ℝ :=
  rpre X N A κ i * (rtar X N Y A κ)ᵀ * prj X N A κ N

/-- The suffix functions `(A (N-1) ⋯ A j p j)ᵀ R Xᵀ (p 0)ᵀ`. -/
def ff (j : ℕ) : Matrix (Fin (d j)) (Fin (d 0)) ℝ :=
  (rsuf X N A κ j)ᵀ * rtar X N Y A κ * Xᵀ * (prj X N A κ 0)ᵀ

/-- The first-order change of `T` when `A l` changes by `M` and `A k` by `M'`. -/
def var1 (k l : ℕ) (M : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ)
    (M' : Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) : Matrix (Fin (d N)) (Fin p) ℝ :=
  suf N A (l + 1) * M * pre X A l + suf N A (k + 1) * M' * pre X A k

/-- The second-order change of `T` when `A l` changes by `M` and `A k` by `M'`, for `k < l`. -/
def var2 (k l : ℕ) (M : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ)
    (M' : Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) : Matrix (Fin (d N)) (Fin p) ℝ :=
  suf N A (l + 1) * M * seg A (k + 1) l * M' * pre X A k

/-- The second variation of `½|T - Y|²` in the direction that changes `A l` by `M` and `A k`
by `M'`. -/
def sv (k l : ℕ) (M : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ)
    (M' : Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) : ℝ :=
  ip (var1 X N A k l M M') (var1 X N A k l M M') + 2 * ip (pre X A N - Y) (var2 X N A k l M M')

end

variable {X : Matrix (Fin (d 0)) (Fin p) ℝ} {N : ℕ} {Y : Matrix (Fin (d N)) (Fin p) ℝ} {A : Chain d}
  {κ : Matrix (Fin p) (Fin (d N)) ℝ}

theorem gg_succ {i : ℕ} (h : i < N) : gg X N Y A κ (i + 1) = A i * gg X N Y A κ i := by
  rw [gg, gg, ← mul_rpre h]; simp only [Matrix.mul_assoc]

theorem ff_pred {j : ℕ} (h : j < N) : ff X N Y A κ j = (A j)ᵀ * ff X N Y A κ (j + 1) := by
  rw [ff, ff, ← rsuf_mul h, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

theorem rsuf_last : rsuf X N A κ N = prj X N A κ N := by rw [rsuf, suf_self, Matrix.one_mul]

theorem ff_last : ff X N Y A κ N = (gg X N Y A κ 0)ᵀ := by
  rw [ff, gg, rsuf_last, rpre, pre_zero]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-! ### The functions along a line -/

section change
variable {l : ℕ} (B : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ)

theorem rtar_bump (hκ : κ * pre X A N * κ = κ) (hl : l < N) :
    rtar X N Y (bump X N A κ l B) κ = rtar X N Y A κ := by
  rw [rtar, rtar, fit_bump B hκ hl]

theorem gg_bump_of_le (hκ : κ * pre X A N * κ = κ) (hl : l < N) {i : ℕ} (hi : i ≤ l) :
    gg X N Y (bump X N A κ l B) κ i = gg X N Y A κ i := by
  rw [gg, gg, rtar_bump B hκ hl, prj_bump B hκ hl le_rfl, rpre, rpre, pre_bump_of_le B hi,
    prj_bump B hκ hl (hi.trans hl.le)]

theorem gg_bump_succ (hκ : κ * pre X A N * κ = κ) (hl : l < N) :
    gg X N Y (bump X N A κ l B) κ (l + 1) =
      gg X N Y A κ (l + 1) + prj X N A κ (l + 1) * B * gg X N Y A κ l := by
  have h1 : rpre X N (bump X N A κ l B) κ (l + 1) =
      rpre X N A κ (l + 1) + prj X N A κ (l + 1) * B * rpre X N A κ l := by
    rw [rpre, prj_bump B hκ hl hl, pre_bump_succ, Matrix.mul_add]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, prj_mul_prj hκ hl]
  rw [gg, rtar_bump B hκ hl, prj_bump B hκ hl le_rfl, h1, Matrix.add_mul, Matrix.add_mul, gg, gg]
  simp only [Matrix.mul_assoc]

theorem ff_bump_of_lt (hκ : κ * pre X A N * κ = κ) (hl : l < N) {j : ℕ} (hj : l < j) (hjN : j ≤ N) :
    ff X N Y (bump X N A κ l B) κ j = ff X N Y A κ j := by
  rw [ff, ff, rtar_bump B hκ hl, prj_bump B hκ hl (Nat.zero_le N), rsuf, rsuf,
    suf_bump_of_lt B hj hjN, prj_bump B hκ hl hjN]

theorem ff_bump_self (hκ : κ * pre X A N * κ = κ) (hl : l < N) :
    ff X N Y (bump X N A κ l B) κ l =
      ff X N Y A κ l + (prj X N A κ l)ᵀ * Bᵀ * ff X N Y A κ (l + 1) := by
  have h1 : rsuf X N (bump X N A κ l B) κ l =
      rsuf X N A κ l + rsuf X N A κ (l + 1) * B * prj X N A κ l := by
    rw [rsuf, prj_bump B hκ hl hl.le, suf_bump_self B hl, Matrix.add_mul]
    congr 1
    rw [Matrix.mul_assoc _ (prj X N A κ l), prj_mul_prj hκ hl.le]
  rw [ff, rtar_bump B hκ hl, prj_bump B hκ hl (Nat.zero_le N), h1, Matrix.transpose_add,
    Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, ff, ff]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

end change

/-! ### The second variation in frame directions -/

theorem sub_target (hκ : κ * pre X A N * κ = κ) {i : ℕ} (hi : i ≤ N) :
    pre X A N - Y = rsuf X N A κ i * rpre X N A κ i - rtar X N Y A κ := by
  rw [rsuf_mul_rpre hκ hi, rtar]; abel

theorem var1_frame {k l : ℕ} (B : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ)
    (B' : Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) :
    var1 X N A k l (prj X N A κ (l + 1) * B * prj X N A κ l) (prj X N A κ (k + 1) * B' * prj X N A κ k) =
      rsuf X N A κ (l + 1) * B * rpre X N A κ l + rsuf X N A κ (k + 1) * B' * rpre X N A κ k := by
  rw [var1, rsuf, rsuf, rpre, rpre]; simp only [Matrix.mul_assoc]

theorem var2_frame {k l : ℕ} (B : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ)
    (B' : Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) :
    var2 X N A k l (prj X N A κ (l + 1) * B * prj X N A κ l) (prj X N A κ (k + 1) * B' * prj X N A κ k) =
      rsuf X N A κ (l + 1) * B * rseg X N A κ (k + 1) l * B' * rpre X N A κ k := by
  rw [var2, rsuf, rseg, rpre]; simp only [Matrix.mul_assoc]

/-- The coefficient of the interior product for the layers `k < N - 1` and `N - 1`. -/
theorem coef_gg {L : ℕ} {Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ} {κ : Matrix (Fin p) (Fin (d (L + 1))) ℝ}
    (k : ℕ) (a : Fin (d (L + 1))) (s : Fin (d k)) :
    (Pi.single a 1 : Fin (d (L + 1)) → ℝ) ⬝ᵥ
      ((rsuf X (L + 1) A κ (L + 1))ᵀ * rtar X (L + 1) Y A κ * (rpre X (L + 1) A κ k)ᵀ) *ᵥ Pi.single s 1 =
        gg X (L + 1) Y A κ k s a := by
  have h : (rsuf X (L + 1) A κ (L + 1))ᵀ * rtar X (L + 1) Y A κ * (rpre X (L + 1) A κ k)ᵀ =
      (gg X (L + 1) Y A κ k)ᵀ := by
    rw [gg, rsuf_last]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [h, single_one_dotProduct, mulVec_single_one]; rfl

/-- The coefficient of the interior product for the layers `0` and `l`. -/
theorem coef_ff (l : ℕ) (a : Fin (d (l + 1))) (s : Fin (d 0)) :
    (Pi.single a 1 : Fin (d (l + 1)) → ℝ) ⬝ᵥ
      ((rsuf X N A κ (l + 1))ᵀ * rtar X N Y A κ * (rpre X N A κ 0)ᵀ) *ᵥ Pi.single s 1 =
        ff X N Y A κ (l + 1) a s := by
  have h : (rsuf X N A κ (l + 1))ᵀ * rtar X N Y A κ * (rpre X N A κ 0)ᵀ = ff X N Y A κ (l + 1) := by
    rw [ff, rpre, pre_zero]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h, single_one_dotProduct, mulVec_single_one]; rfl

theorem eq_zero_of_forall_scale {c b : ℝ} (h : ∀ σ : ℝ, 0 ≤ c + σ * b) : b = 0 := by
  by_contra hb
  have h1 := h (-(c + 1) / b)
  rw [div_mul_cancel₀ _ hb] at h1
  linarith

/-- **Lemma 9.1.** At a point with positive semidefinite second variation and `T κ T = T` the
interior product vanishes, unless `gg 0 = 0`. -/
theorem rseg_eq_zero_of_psd {L : ℕ} (hL : 1 ≤ L) {Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ}
    {κ : Matrix (Fin p) (Fin (d (L + 1))) ℝ} (hκ : κ * pre X A (L + 1) * κ = κ)
    (hfit : pre X A (L + 1) * κ * pre X A (L + 1) = pre X A (L + 1))
    (hpsd : ∀ M M', 0 ≤ sv X (L + 1) Y A 0 L M M') (hgg : gg X (L + 1) Y A κ 0 ≠ 0) :
    rseg X (L + 1) A κ 1 L = 0 := by
  obtain ⟨s, a, hsa⟩ : ∃ s a, gg X (L + 1) Y A κ 0 s a ≠ 0 := by
    by_contra h; push Not at h; exact hgg (by ext s a; exact h s a)
  have hQ : ∀ i ≤ L + 1, rsuf X (L + 1) A κ i * rpre X (L + 1) A κ i = 0 := fun i hi => by
    rw [rsuf_mul_rpre hκ hi, hfit, sub_self]
  -- the second variation in directions of rank one
  have key : ∀ (y : Fin (d L) → ℝ) (x : Fin (d 1) → ℝ) (σ σ' : ℝ),
      0 ≤ ip (σ • vecMulVec (rsuf X (L + 1) A κ (L + 1) *ᵥ Pi.single a 1) (y ᵥ* rpre X (L + 1) A κ L) +
            σ' • vecMulVec (rsuf X (L + 1) A κ 1 *ᵥ x) (Pi.single s 1 ᵥ* rpre X (L + 1) A κ 0))
          (σ • vecMulVec (rsuf X (L + 1) A κ (L + 1) *ᵥ Pi.single a 1) (y ᵥ* rpre X (L + 1) A κ L) +
            σ' • vecMulVec (rsuf X (L + 1) A κ 1 *ᵥ x) (Pi.single s 1 ᵥ* rpre X (L + 1) A κ 0)) -
          2 * (σ * σ') * ((y ⬝ᵥ rseg X (L + 1) A κ 1 L *ᵥ x) * gg X (L + 1) Y A κ 0 s a) := by
    intro y x σ σ'
    have h := hpsd (prj X (L + 1) A κ (L + 1) * (σ • vecMulVec (Pi.single a 1) y) * prj X (L + 1) A κ L)
      (prj X (L + 1) A κ (0 + 1) * (σ' • vecMulVec x (Pi.single s 1)) * prj X (L + 1) A κ 0)
    rw [sv, var1_frame, var2_frame, sub_target hκ le_rfl, hQ _ le_rfl, zero_sub, ip_neg_left] at h
    have e1 : rsuf X (L + 1) A κ (L + 1) * (σ • vecMulVec (Pi.single a 1) y) * rpre X (L + 1) A κ L =
        σ • vecMulVec (rsuf X (L + 1) A κ (L + 1) *ᵥ Pi.single a 1) (y ᵥ* rpre X (L + 1) A κ L) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_mul]
    have e2 : rsuf X (L + 1) A κ (0 + 1) * (σ' • vecMulVec x (Pi.single s 1)) * rpre X (L + 1) A κ 0 =
        σ' • vecMulVec (rsuf X (L + 1) A κ 1 *ᵥ x) (Pi.single s 1 ᵥ* rpre X (L + 1) A κ 0) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_mul]
    have e3 : ip (rtar X (L + 1) Y A κ) (rsuf X (L + 1) A κ (L + 1) * (σ • vecMulVec (Pi.single a 1) y) *
        rseg X (L + 1) A κ (0 + 1) L * (σ' • vecMulVec x (Pi.single s 1)) * rpre X (L + 1) A κ 0) =
        σ * σ' * ((y ⬝ᵥ rseg X (L + 1) A κ 1 L *ᵥ x) * gg X (L + 1) Y A κ 0 s a) := by
      rw [← coef_gg (X := X) (A := A) (Y := Y) (κ := κ) 0 a s, ← ip_two]
      simp only [Matrix.mul_smul, Matrix.smul_mul, ip_smul_right]
      ring
    rw [e1, e2, e3] at h
    linarith
  -- a vector that annihilates `Θ a₁` annihilates `Θ`
  have h1 : ∀ y : Fin (d L) → ℝ, y ᵥ* rpre X (L + 1) A κ L = 0 → ∀ x, y ⬝ᵥ rseg X (L + 1) A κ 1 L *ᵥ x = 0 := by
    intro y hy x
    have h2 := eq_zero_of_forall_scale (b := -2 * ((y ⬝ᵥ rseg X (L + 1) A κ 1 L *ᵥ x) *
      gg X (L + 1) Y A κ 0 s a)) fun σ => by
        have h3 := key y x σ 1
        have h4 : vecMulVec (rsuf X (L + 1) A κ (L + 1) *ᵥ Pi.single a 1) (0 : Fin p → ℝ) = 0 := by
          ext i j; simp [vecMulVec_apply]
        rw [hy, h4, smul_zero, zero_add] at h3
        calc (0:ℝ) ≤ _ := h3
          _ = _ + σ * (-2 * ((y ⬝ᵥ rseg X (L + 1) A κ 1 L *ᵥ x) * gg X (L + 1) Y A κ 0 s a)) := by ring
    have h5 : (y ⬝ᵥ rseg X (L + 1) A κ 1 L *ᵥ x) * gg X (L + 1) Y A κ 0 s a = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_right hsa
  have h2 : rsuf X (L + 1) A κ 1 = 0 := by
    rw [← rsuf_mul_rseg hκ hL (Nat.le_succ L)]
    ext i j
    have h3 : (rsuf X (L + 1) A κ L i) ᵥ* rpre X (L + 1) A κ L = 0 := by
      ext t
      exact congrFun (congrFun (hQ L (Nat.le_succ L)) i) t
    have h4 := h1 _ h3 (Pi.single j 1)
    rw [mulVec_single_one] at h4
    exact h4
  have h3 : ∀ (y : Fin (d L) → ℝ) (x : Fin (d 1) → ℝ), y ⬝ᵥ rseg X (L + 1) A κ 1 L *ᵥ x = 0 := by
    intro y x
    have h2 := eq_zero_of_forall_scale (b := -2 * ((y ⬝ᵥ rseg X (L + 1) A κ 1 L *ᵥ x) *
      gg X (L + 1) Y A κ 0 s a)) fun σ => by
        have h3 := key y x 1 σ
        have h4 : ∀ w : Fin p → ℝ, vecMulVec (0 : Fin (d (L + 1)) → ℝ) w = 0 := by
          intro w; ext i j; simp [vecMulVec_apply]
        rw [h2, Matrix.zero_mulVec, h4, smul_zero, add_zero] at h3
        calc (0:ℝ) ≤ _ := h3
          _ = _ + σ * (-2 * ((y ⬝ᵥ rseg X (L + 1) A κ 1 L *ᵥ x) * gg X (L + 1) Y A κ 0 s a)) := by ring
    have h5 : (y ⬝ᵥ rseg X (L + 1) A κ 1 L *ᵥ x) * gg X (L + 1) Y A κ 0 s a = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_right hsa
  ext i j
  have h4 := h3 (Pi.single i 1) (Pi.single j 1)
  rwa [mulVec_single_one, single_one_dotProduct] at h4

/-- A critical point with `gg 0 = 0` is a minimizer among all products `K X`. -/
theorem isMin_of_gg_eq_zero (hfit : pre X A N * κ * pre X A N = pre X A N)
    (h1 : (pre X A N - Y) * (pre X A N)ᵀ = 0) (h2 : (suf N A 0)ᵀ * (pre X A N - Y) * Xᵀ = 0)
    (hgg : gg X N Y A κ 0 = 0) (K : Matrix (Fin (d N)) (Fin (d 0)) ℝ) :
    ip (pre X A N - Y) (pre X A N - Y) ≤ ip (K * X - Y) (K * X - Y) := by
  have hT : suf N A 0 * X = pre X A N := rfl
  have hR : rtar X N Y A κ = -(pre X A N - Y) := by rw [rtar, hfit]; abel
  have h3 : pre X A N * (rtar X N Y A κ)ᵀ = 0 := by
    rw [hR, Matrix.transpose_neg, Matrix.mul_neg, neg_eq_zero, ← Matrix.transpose_inj,
      Matrix.transpose_mul, Matrix.transpose_transpose, h1, Matrix.transpose_zero]
  have h4 : X * (rtar X N Y A κ)ᵀ * suf N A 0 = 0 := by
    rw [hR, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_eq_zero, ← Matrix.transpose_inj,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, h2,
      Matrix.transpose_zero]
  have h5 : gg X N Y A κ 0 = X * (rtar X N Y A κ)ᵀ := by
    have e1 : rpre X N A κ 0 * (rtar X N Y A κ)ᵀ = X * (rtar X N Y A κ)ᵀ := by
      rw [rpre, prj, pre_zero, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]
      have : X * κ * suf N A 0 * X * (rtar X N Y A κ)ᵀ = X * κ * (pre X A N * (rtar X N Y A κ)ᵀ) := by
        rw [← hT]; simp only [Matrix.mul_assoc]
      rw [this, h3, Matrix.mul_zero, sub_zero]
    rw [gg, e1, prj, suf_self, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one]
    have : X * (rtar X N Y A κ)ᵀ * (pre X A N * κ) = X * (rtar X N Y A κ)ᵀ * suf N A 0 * (X * κ) := by
      rw [← hT]; simp only [Matrix.mul_assoc]
    rw [this, h4, Matrix.zero_mul, sub_zero]
  have h6 : (pre X A N - Y) * Xᵀ = 0 := by
    have h7 := h5.symm.trans hgg
    rw [hR, Matrix.transpose_neg, Matrix.mul_neg, neg_eq_zero, ← Matrix.transpose_inj,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h7
    exact h7
  have h8 : K * X - Y = (pre X A N - Y) + (K - suf N A 0) * X := by
    rw [Matrix.sub_mul, hT]; abel
  have h9 : ip ((K - suf N A 0) * X) (pre X A N - Y) = 0 := by rw [ip_mul_right, h6, ip_zero_right]
  rw [h8, ip_add_left, ip_add_right, ip_add_right, h9, ip_comm (pre X A N - Y) ((K - suf N A 0) * X), h9]
  linarith [ip_self_nonneg ((K - suf N A 0) * X)]

end LinearFlow
