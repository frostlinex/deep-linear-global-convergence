module

public import LinearFlow.Chart.Lemma81
public import LinearFlow.Network.TwoFunctions

/-!
# Lemma 7.1(b), (c), and the charts at the points of Section 9

At a critical point with positive semidefinite Hessian the missed singular values are not larger than the
fitted ones. If the point is not a global minimizer, the rank of `Π̃` is smaller than `r_M` and `r_max`. So
Lemma 8.1 applies at all these points.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ} {L p : ℕ}
variable {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ} {W : Point (nPar d (L + 1))}

theorem ip_single {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (a : m) (b : n) (x : ℝ)
    (B : Matrix m n ℝ) : ip (Matrix.single a b x) B = x * B a b := by
  rw [ip, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

namespace NormalForm
variable (h : NormalForm X Y W)
include h

theorem pre_eq : pre X (fac W) (L + 1) = pre (X * h.O) (fac W) (L + 1) * h.Oᵀ := by
  rw [pre, pre, Matrix.mul_assoc, h.row]

/-- **Lemma 7.1(b).** If the Hessian is positive semidefinite, the missed singular values are at most the
fitted ones. -/
theorem missed_le (hL : 1 ≤ L) (hpsd : ∀ ξ, 0 ≤ ⟪fderiv ℝ (gradient (loss X Y)) W ξ, ξ⟫) (i : Fin h.r) (j : ℕ)
    (hj : j < X.rank - h.r) (hj' : j < d (L + 1) - h.r) : h.s j ≤ h.σ i := by
  obtain ⟨K, hK⟩ := h.inj
  let A := fac W
  let T := pre (X * h.O) A (L + 1)
  let D₀ := blk₀ (d (L + 1) - h.r) (X.rank - h.r) h.σ
  let D := blk (d (L + 1) - h.r) (X.rank - h.r) h.σ h.s
  let ko : Matrix (Fin h.r ⊕ Fin (d (L + 1) - h.r)) (Fin h.r ⊕ Fin (d (L + 1) - h.r)) ℝ :=
    Matrix.single (Sum.inr ⟨j, hj'⟩) (Sum.inl i) 1
  let ki : Matrix (Fin h.r ⊕ Fin (X.rank - h.r)) (Fin h.r ⊕ Fin (X.rank - h.r)) ℝ :=
    Matrix.single (Sum.inl i) (Sum.inr ⟨j, hj⟩) 1
  have hT : T = h.U * D₀ * h.Vᵀ := h.product
  have hKX : K * X = h.Oᵀ := by
    calc K * X = K * (X * h.O) * h.Oᵀ := by rw [Matrix.mul_assoc K, h.row]
      _ = _ := by rw [hK, Matrix.one_mul]
  let M₁ : Matrix (Fin (d (L + 1))) (Fin (d L)) ℝ := h.U * ko * h.Uᵀ * A L
  let M₂ : Matrix (Fin (d (0 + 1))) (Fin (d 0)) ℝ := A 0 * (X * h.O * (h.V * ki * h.Vᵀ) * K)
  have hUT : h.U * ko * h.Uᵀ * T = h.U * (ko * D₀) * h.Vᵀ := by
    rw [hT]
    calc h.U * ko * h.Uᵀ * (h.U * D₀ * h.Vᵀ) = h.U * ko * (h.Uᵀ * h.U) * D₀ * h.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h.orthU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hTV : T * (h.V * ki * h.Vᵀ) = h.U * (D₀ * ki) * h.Vᵀ := by
    rw [hT]
    calc h.U * D₀ * h.Vᵀ * (h.V * ki * h.Vᵀ) = h.U * D₀ * (h.Vᵀ * h.V) * ki * h.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h.orthV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  -- the first and the second variation of the product
  have hlast : suf (L + 1) A (0 + 1) * M₂ * pre X A 0 = T * (h.V * ki * h.Vᵀ) * h.Oᵀ := by
    have e1 : suf (L + 1) A (0 + 1) * A 0 = suf (L + 1) A 0 := (suf_first (Nat.succ_pos L)).symm
    calc suf (L + 1) A (0 + 1) * M₂ * pre X A 0
        = suf (L + 1) A (0 + 1) * A 0 * (X * h.O) * (h.V * ki * h.Vᵀ) * (K * X) := by
          rw [pre_zero]; simp only [M₂, Matrix.mul_assoc]
      _ = _ := by rw [e1, hKX]; rfl
  have hv1 : var1 X (L + 1) A 0 L M₁ M₂ = h.U * (ko * D₀ + D₀ * ki) * h.Vᵀ * h.Oᵀ := by
    have e1 : suf (L + 1) A (L + 1) * M₁ * pre X A L = h.U * (ko * D₀) * h.Vᵀ * h.Oᵀ := by
      calc suf (L + 1) A (L + 1) * M₁ * pre X A L = h.U * ko * h.Uᵀ * (A L * pre X A L) := by
            rw [suf_self, Matrix.one_mul]; simp only [M₁, Matrix.mul_assoc]
        _ = h.U * ko * h.Uᵀ * T * h.Oᵀ := by rw [← pre_succ, h.pre_eq, ← Matrix.mul_assoc]
        _ = _ := by rw [hUT]
    rw [var1, e1, hlast, hTV, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  have hv2 : var2 X (L + 1) A 0 L M₁ M₂ = h.U * (ko * D₀ * ki) * h.Vᵀ * h.Oᵀ := by
    have e1 : A L * seg A (0 + 1) L * A 0 = seg A 0 (L + 1) := by
      rw [seg_succ A (Nat.zero_le L), seg_first A (by omega : 0 < L), Matrix.mul_assoc]
    calc var2 X (L + 1) A 0 L M₁ M₂
        = h.U * ko * h.Uᵀ * (A L * seg A (0 + 1) L * A 0 * (X * h.O)) * (h.V * ki * h.Vᵀ) * (K * X) := by
          rw [var2, suf_self, Matrix.one_mul, pre_zero]; simp only [M₁, M₂, Matrix.mul_assoc]
      _ = h.U * ko * h.Uᵀ * T * (h.V * ki * h.Vᵀ) * h.Oᵀ := by rw [e1, hKX]; rfl
      _ = _ := by
          rw [hUT]
          calc h.U * (ko * D₀) * h.Vᵀ * (h.V * ki * h.Vᵀ) * h.Oᵀ =
                h.U * (ko * D₀) * (h.Vᵀ * h.V) * ki * h.Vᵀ * h.Oᵀ := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [h.orthV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hO : ∀ B C : Matrix (Fin (d (L + 1))) (Fin X.rank) ℝ, ip (B * h.Oᵀ) (C * h.Oᵀ) = ip B C := fun B C => by
    rw [ip_mul_right, Matrix.transpose_transpose, Matrix.mul_assoc, h.orthO, Matrix.mul_one]
  have hE : ∀ B : Matrix (Fin (d (L + 1))) (Fin X.rank) ℝ, ip (pre X A (L + 1) - Y) (B * h.Oᵀ) = ip (T - Y * h.O) B := by
    intro B
    rw [ip_comm, ip_mul_right, Matrix.transpose_transpose, ip_comm, Matrix.sub_mul, h.pre_eq, Matrix.mul_assoc, h.orthO,
      Matrix.mul_one]
  -- products of matrix units
  have hD1 : ∀ c, D₀ (Sum.inl i) c = if c = Sum.inl i then h.σ i else 0 := by
    rintro (c | c)
    · show Matrix.diagonal h.σ i c = _
      by_cases hc : c = i
      · subst hc; simp
      · rw [Matrix.diagonal_apply_ne _ (Ne.symm hc), ite_eq_right (fun hh => hc (Sum.inl.inj hh))]
    · show (0:ℝ) = _
      rw [ite_eq_right (by simp)]
  have hD2 : ∀ c, D₀ c (Sum.inl i) = if c = Sum.inl i then h.σ i else 0 := by
    rintro (c | c)
    · show Matrix.diagonal h.σ c i = _
      by_cases hc : c = i
      · subst hc; simp
      · rw [Matrix.diagonal_apply_ne _ hc, ite_eq_right (fun hh => hc (Sum.inl.inj hh))]
    · show (0:ℝ) = _
      rw [ite_eq_right (by simp)]
  have p1 : ko * D₀ = Matrix.single (Sum.inr ⟨j, hj'⟩) (Sum.inl i) (h.σ i) := by
    ext a c
    by_cases ha : a = Sum.inr ⟨j, hj'⟩
    · subst ha
      rw [Matrix.single_mul_apply_same, one_mul, hD1, Matrix.single_apply]
      by_cases hc : c = Sum.inl i
      · subst hc; simp
      · rw [ite_eq_right hc, ite_eq_right fun hh => hc hh.2.symm]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ ha, Matrix.single_apply, ite_eq_right fun hh => ha hh.1.symm]
  have p2 : D₀ * ki = Matrix.single (Sum.inl i) (Sum.inr ⟨j, hj⟩) (h.σ i) := by
    ext a c
    by_cases hc : c = Sum.inr ⟨j, hj⟩
    · subst hc
      rw [Matrix.mul_single_apply_same, mul_one, hD2, Matrix.single_apply]
      by_cases ha : a = Sum.inl i
      · subst ha; simp
      · rw [ite_eq_right ha, ite_eq_right fun hh => ha hh.1.symm]
    · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hc, Matrix.single_apply, ite_eq_right fun hh => hc hh.2.symm]
  have p3 : ko * D₀ * ki = Matrix.single (Sum.inr ⟨j, hj'⟩) (Sum.inr ⟨j, hj⟩) (h.σ i) := by
    rw [p1, Matrix.single_mul_single_same, mul_one]
  have q1 : ip (var1 X (L + 1) A 0 L M₁ M₂) (var1 X (L + 1) A 0 L M₁ M₂) = 2 * h.σ i ^ 2 := by
    rw [hv1, hO, ip_orth h.orthU h.orthV, p1, p2, ip_add_left, ip_add_right, ip_add_right, ip_single, ip_single,
      ip_single, ip_single, Matrix.single_apply_same, Matrix.single_apply_same, Matrix.single_apply, Matrix.single_apply]
    simp; ring
  have q2 : ip (pre X A (L + 1) - Y) (var2 X (L + 1) A 0 L M₁ M₂) = -(h.σ i * h.s j) := by
    have e1 : T - Y * h.O = h.U * (D₀ - D) * h.Vᵀ := by
      rw [hT, h.target, Matrix.mul_sub, Matrix.sub_mul]
    rw [hv2, hE, e1, ip_orth h.orthU h.orthV, p3, ip_comm, ip_single, Matrix.sub_apply]
    have e2 : D₀ (Sum.inr ⟨j, hj'⟩) (Sum.inr ⟨j, hj⟩) = 0 := rfl
    have e3 : D (Sum.inr ⟨j, hj'⟩) (Sum.inr ⟨j, hj⟩) = h.s j := by
      show rdiag _ _ h.s ⟨j, hj'⟩ ⟨j, hj⟩ = _
      rw [rdiag, Matrix.of_apply, ite_eq_left rfl]
    rw [e2, e3]; ring
  have h1 := hpsd (vec (L + 1) (one L M₁ + one 0 M₂))
  rw [hessian_loss W (by omega : 0 < L) (Nat.lt_succ_self L), sv, q1, q2] at h1
  have h2 := h.σ_pos i
  by_contra hlt
  push Not at hlt
  nlinarith

/-- If the missed part vanishes, the point is a global minimizer. -/
theorem isGlobalMin_of_missed_eq_zero (h0 : rdiag (d (L + 1) - h.r) (X.rank - h.r) h.s = 0) : IsGlobalMin X Y W := by
  intro W'
  rw [loss_reduced Y h.orthO h.row W, loss_reduced Y h.orthO h.row W']
  have e1 : (redY (Y * h.O) : Matrix (Fin (redW d X.rank (L + 1))) (Fin (redW d X.rank 0)) ℝ) =
      seg (fac (redL L (X * h.O) W)) 0 (L + 1) := by
    rw [seg_redL]
    show Y * h.O = _
    rw [h.product, h.target, blk, h0, blk₀]
  have e2 : loss (d := redW d X.rank) (N := L + 1) 1 (redY (Y * h.O)) (redL L (X * h.O) W) = 0 := by
    rw [loss, pre_one, e1, sub_self, ip_zero_left, mul_zero]
  rw [e2]
  have e3 : 0 ≤ loss (d := redW d X.rank) (N := L + 1) 1 (redY (Y * h.O)) (redL L (X * h.O) W') :=
    mul_nonneg (by norm_num) (ip_self_nonneg _)
  linarith

/-- If the point is not a global minimizer, the first missed singular value is positive. -/
theorem missed_pos (hnot : ¬ IsGlobalMin X Y W) : 0 < h.s 0 ∧ h.r < X.rank ∧ h.r < d (L + 1) := by
  have h1 : rdiag (d (L + 1) - h.r) (X.rank - h.r) h.s ≠ 0 := fun h0 => hnot (h.isGlobalMin_of_missed_eq_zero h0)
  obtain ⟨l, j, hlj⟩ := exists_ne_entry h1
  have h2 : l.val = j.val ∧ h.s j.val ≠ 0 := by
    rw [rdiag, Matrix.of_apply] at hlj
    by_cases he : l.val = j.val
    · rw [ite_eq_left he] at hlj; exact ⟨he, hlj⟩
    · rw [ite_eq_right he] at hlj; exact absurd rfl hlj
  refine ⟨lt_of_lt_of_le (lt_of_le_of_ne (h.s_nonneg _) (Ne.symm h2.2)) (h.s_anti (Nat.zero_le j.val)), ?_, ?_⟩
  · have := j.2; omega
  · have := l.2; omega

omit h in
/-- A lower bound for the rank from a factorization of an identity matrix. -/
theorem card_le_rank {ι m n : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n] {A : Matrix ι m ℝ}
    {M : Matrix m n ℝ} {B : Matrix n ι ℝ} (hh : A * M * B = 1) : Fintype.card ι ≤ M.rank := by
  have h1 : (1 : Matrix ι ι ℝ).rank = Fintype.card ι := Matrix.rank_one
  rw [← h1, ← hh]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The number `r` is the rank of `Π̃`. -/
theorem rank_product : (pre (X * h.O) (fac W) (L + 1)).rank = h.r := by
  let S' : Matrix (Fin h.r) (Fin h.r) ℝ := Matrix.diagonal fun i => (h.σ i)⁻¹
  apply le_antisymm
  · -- the product is `U₁ S V₁ᵀ`
    have h1 : pre (X * h.O) (fac W) (L + 1) = h.U.toCols₁ * (Matrix.diagonal h.σ * h.V.toCols₁ᵀ) := by
      rw [h.product]
      ext i j
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply, blk₀, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, zero_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => mul_assoc _ _ _
    rw [h1]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · have h1 : S' * h.U.toCols₁ᵀ * pre (X * h.O) (fac W) (L + 1) * h.V.toCols₁ = 1 := by
      calc S' * h.U.toCols₁ᵀ * pre (X * h.O) (fac W) (L + 1) * h.V.toCols₁
          = S' * (h.U.toCols₁ᵀ * pre (X * h.O) (fac W) (L + 1) * h.V.toCols₁) := by simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [h.fitted_block, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
            congr 1; funext i; exact inv_mul_cancel₀ (h.σ_pos i).ne'
    have := card_le_rank h1
    rwa [Fintype.card_fin] at this

/-- `r_M = rank M = rank(Y Xᵀ)`, with `M = Y O`. -/
theorem rank_target : (Y * h.O).rank = (Y * Xᵀ).rank := by
  obtain ⟨K, hK⟩ := h.inj
  have e1 : Y * Xᵀ = Y * h.O * (X * h.O)ᵀ := by
    conv_lhs => rw [← h.row]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  apply le_antisymm
  · have : Y * h.O = Y * Xᵀ * Kᵀ := by
      rw [e1, Matrix.mul_assoc, ← Matrix.transpose_mul, hK, Matrix.transpose_one, Matrix.mul_one]
    rw [this]; exact Matrix.rank_mul_le_left _ _
  · rw [e1]; exact Matrix.rank_mul_le_left _ _

/-- If `s j` is positive, `M` has an invertible diagonal block of size `r + j + 1`. -/
theorem lt_rank_of_missed_pos {j : ℕ} (hj : j < X.rank - h.r) (hj' : j < d (L + 1) - h.r) (hs : 0 < h.s j) :
    h.r + j < (Y * Xᵀ).rank := by
  rw [← h.rank_target]
  let D := blk (d (L + 1) - h.r) (X.rank - h.r) h.σ h.s
  let f : Fin h.r ⊕ Fin (j + 1) → Fin h.r ⊕ Fin (d (L + 1) - h.r) :=
    Sum.map id fun k => ⟨k.val, (Nat.lt_succ_iff.1 k.2).trans_lt hj'⟩
  let g : Fin h.r ⊕ Fin (j + 1) → Fin h.r ⊕ Fin (X.rank - h.r) :=
    Sum.map id fun k => ⟨k.val, (Nat.lt_succ_iff.1 k.2).trans_lt hj⟩
  let δ : Fin h.r ⊕ Fin (j + 1) → ℝ := Sum.elim h.σ fun k => h.s k.val
  have hδ : ∀ x, δ x ≠ 0 := by
    rintro (x | x)
    · exact (h.σ_pos x).ne'
    · exact (hs.trans_le (h.s_anti (Nat.lt_succ_iff.1 x.2))).ne'
  have hsub : D.submatrix f g = Matrix.diagonal δ := by
    ext (x | x) (y | y)
    · show Matrix.diagonal h.σ x y = _
      by_cases hxy : x = y
      · subst hxy; simp [δ]
      · rw [Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ fun hh => hxy (Sum.inl.inj hh)]
    · show (0:ℝ) = _
      rw [Matrix.diagonal_apply_ne _ (by simp)]
    · show (0:ℝ) = _
      rw [Matrix.diagonal_apply_ne _ (by simp)]
    · show (if x.val = y.val then h.s y.val else 0) = Matrix.diagonal δ (Sum.inr x) (Sum.inr y)
      by_cases hxy : x = y
      · subst hxy; rw [ite_eq_left rfl, Matrix.diagonal_apply_eq]; rfl
      · rw [ite_eq_right fun hh => hxy (Fin.ext hh), Matrix.diagonal_apply_ne _ fun hh => hxy (Sum.inr.inj hh)]
  let Io : Matrix (Fin h.r ⊕ Fin (j + 1)) (Fin h.r ⊕ Fin (d (L + 1) - h.r)) ℝ :=
    (1 : Matrix (Fin h.r ⊕ Fin (d (L + 1) - h.r)) (Fin h.r ⊕ Fin (d (L + 1) - h.r)) ℝ).submatrix f id
  let Ii : Matrix (Fin h.r ⊕ Fin (X.rank - h.r)) (Fin h.r ⊕ Fin (j + 1)) ℝ :=
    (1 : Matrix (Fin h.r ⊕ Fin (X.rank - h.r)) (Fin h.r ⊕ Fin (X.rank - h.r)) ℝ).submatrix id g
  have hone : Matrix.diagonal (fun x => (δ x)⁻¹) * (Io * h.Uᵀ) * (Y * h.O) * (h.V * Ii) = 1 := by
    have e3 : h.Uᵀ * (Y * h.O) * h.V = D := by
      rw [h.target]
      calc h.Uᵀ * (h.U * D * h.Vᵀ) * h.V = (h.Uᵀ * h.U) * D * (h.Vᵀ * h.V) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h.orthU, h.orthV, Matrix.one_mul, Matrix.mul_one]
    have e4 : Io * D * Ii = D.submatrix f g := by
      ext x y
      simp [Io, Ii, Matrix.mul_apply, Matrix.one_apply]
    calc Matrix.diagonal (fun x => (δ x)⁻¹) * (Io * h.Uᵀ) * (Y * h.O) * (h.V * Ii)
        = Matrix.diagonal (fun x => (δ x)⁻¹) * (Io * (h.Uᵀ * (Y * h.O) * h.V) * Ii) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [e3, e4, hsub, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext x; exact inv_mul_cancel₀ (hδ x)
  have := card_le_rank hone
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
  omega

/-- If `s j = 0`, all later `s k` vanish too, and `M` factors through `r + j` coordinates. -/
theorem rank_le_of_missed_eq_zero {j : ℕ} (hj : j < X.rank - h.r) (h0 : h.s j = 0) :
    (Y * Xᵀ).rank ≤ h.r + j := by
  have hz : ∀ k, j ≤ k → h.s k = 0 := fun k hk => le_antisymm ((h.s_anti hk).trans h0.le) (h.s_nonneg k)
  let D := blk (d (L + 1) - h.r) (X.rank - h.r) h.σ h.s
  let ι : Fin h.r ⊕ Fin j → Fin h.r ⊕ Fin (X.rank - h.r) := Sum.map id fun k => ⟨k.val, k.2.trans hj⟩
  have hD : D = D.submatrix id ι *
      (1 : Matrix (Fin h.r ⊕ Fin (X.rank - h.r)) (Fin h.r ⊕ Fin (X.rank - h.r)) ℝ).submatrix ι id := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, id, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    have hιinj : Function.Injective ι := by
      rintro (a | a) (b | b) hab
      · exact congrArg Sum.inl (Sum.inl.inj hab)
      · exact absurd hab (by simp [ι])
      · exact absurd hab (by simp [ι])
      · have := Sum.inr.inj hab
        exact congrArg Sum.inr (Fin.ext (congrArg (fun z : Fin (X.rank - h.r) => z.val) this))
    by_cases hy : ∃ z, ι z = y
    · obtain ⟨z, rfl⟩ := hy
      rw [Finset.sum_eq_single z]
      · rw [ite_eq_left rfl]
      · intro w _ hw; rw [ite_eq_right fun hh => hw (hιinj hh)]
      · simp
    · rw [Finset.sum_eq_zero fun z _ => ite_eq_right fun hh => hy ⟨z, hh⟩]
      rcases y with y | y
      · exact absurd ⟨Sum.inl y, rfl⟩ hy
      · have hyj : j ≤ y.val := by
          by_contra hlt
          exact hy ⟨Sum.inr ⟨y.val, not_le.1 hlt⟩, rfl⟩
        rcases x with x | x
        · rfl
        · show rdiag _ _ h.s x y = 0
          rw [rdiag, Matrix.of_apply, hz _ hyj]; simp
  rw [← h.rank_target]
  calc (Y * h.O).rank ≤ D.rank := by
        rw [h.target]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    _ ≤ (D.submatrix id ι).rank := by
        have := Matrix.rank_mul_le_left (D.submatrix id ι)
          ((1 : Matrix (Fin h.r ⊕ Fin (X.rank - h.r)) (Fin h.r ⊕ Fin (X.rank - h.r)) ℝ).submatrix ι id)
        rwa [← hD] at this
    _ ≤ h.r + j := by
        have := Matrix.rank_le_card_width (D.submatrix id ι)
        rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this

/-- **Lemma 7.1(a), the size of `S_⊥`.** Of the numbers `s 0 ≥ s 1 ≥ … ≥ 0` on the diagonal of `M_⊥`, exactly the first
`r_M - r` are positive, where `r_M = rank(Y Xᵀ)`. -/
theorem missed_pos_iff {j : ℕ} (hj : j < X.rank - h.r) (hj' : j < d (L + 1) - h.r) :
    0 < h.s j ↔ j < (Y * Xᵀ).rank - h.r := by
  refine ⟨fun hs => by have := h.lt_rank_of_missed_pos hj hj' hs; omega, fun hlt => ?_⟩
  refine lt_of_le_of_ne (h.s_nonneg j) fun h0 => ?_
  have := h.rank_le_of_missed_eq_zero hj h0.symm
  omega

/-- **Lemma 7.1(c).** If the Hessian is positive semidefinite and the point is not a global minimizer, then
`r < min(r_M, r_max)`, where `r_M = rank(Y Xᵀ)` and `r_max = min(r_X, d_1, …, d_N)`. -/
theorem rank_lt (hcrit : gradient (loss X Y) W = 0)
    (hpsd : ∀ ξ, 0 ≤ ⟪fderiv ℝ (gradient (loss X Y)) W ξ, ξ⟫) (hnot : ¬ IsGlobalMin X Y W) :
    h.r < (Y * Xᵀ).rank ∧ h.r < X.rank ∧ ∀ i, 1 ≤ i → i ≤ L + 1 → h.r < d i := by
  obtain ⟨hs0, hr1, hr2⟩ := h.missed_pos hnot
  refine ⟨h.lt_rank_of_missed_pos (j := 0) (Nat.sub_pos_of_lt hr1) (Nat.sub_pos_of_lt hr2) hs0, hr1, fun i hi hiL => ?_⟩
  -- the widths
  rcases hiL.lt_or_eq with hiL | rfl
  swap
  · exact hr2
  refine lt_of_le_of_ne (h.r_le_width hiL.le) fun heq => hnot fun W' => ?_
  let S' : Matrix (Fin h.r) (Fin h.r) ℝ := Matrix.diagonal fun i => (h.σ i)⁻¹
  let κ : Matrix (Fin p) (Fin (d (L + 1))) ℝ := h.O * (h.V.toCols₁ * S' * h.U.toCols₁ᵀ)
  let J := pre (X * h.O) (fac W) i * h.V.toCols₁
  let K := S' * h.U.toCols₁ᵀ * suf (L + 1) (fac W) i
  have hKJ : K * J = 1 := by
    calc K * J = S' * (h.U.toCols₁ᵀ * (suf (L + 1) (fac W) i * pre (X * h.O) (fac W) i) * h.V.toCols₁) := by
          simp only [K, J, Matrix.mul_assoc]
      _ = 1 := by
          rw [suf_mul_pre hiL.le, h.fitted_block, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext i; exact inv_mul_cancel₀ (h.σ_pos i).ne'
  have hp : prj X (L + 1) (fac W) κ i = 0 := by
    have e1 : prj X (L + 1) (fac W) κ i = 1 - J * K := by
      rw [prj, pre]; simp only [κ, J, K, pre, Matrix.mul_assoc]
    rw [e1]
    have e2 := proj_of_square (b := 0) (by omega : d i = h.r + 0) hKJ (E := 0) (D := 0) (by simp)
    rw [← e2]; simp
  obtain ⟨h1, h2⟩ := crit_eqs hcrit
  have hsv : ∀ M M', 0 ≤ sv X (L + 1) Y (fac W) 0 L M M' := fun M M' => by
    rw [← hessian_loss W (by omega) (Nat.lt_succ_self L)]; exact hpsd _
  have := isMin_of_prj_eq_zero hi (by omega) h1 h2 hsv hp (fac W')
  rw [loss, loss]
  exact mul_le_mul_of_nonneg_left this (by norm_num)

end NormalForm

/-- **The charts of Section 9.1.** At every critical point with positive semidefinite Hessian that is not a
global minimizer there is a normal form with `r < min(r_M, r_max)` and with missed singular values not larger than
the fitted ones, and Lemma 8.1 gives a chart around the point. -/
theorem exists_chart_of_saddle (hL : 1 ≤ L) (hcrit : gradient (loss X Y) W = 0)
    (hpsd : ∀ ξ, 0 ≤ ⟪fderiv ℝ (gradient (loss X Y)) W ξ, ξ⟫) (hnot : ¬ IsGlobalMin X Y W) :
    ∃ h : NormalForm X Y W, (h.r < (Y * Xᵀ).rank ∧ h.r < X.rank ∧ ∀ i, 1 ≤ i → i ≤ L + 1 → h.r < d i) ∧
      (∀ i j, j < X.rank - h.r → j < d (L + 1) - h.r → h.s j ≤ h.σ i) ∧
      ∃ (m k : ℕ) (Ψ : OpenPartialHomeomorph (Point (nPar d (L + 1)))
        ((Point m × Point (nPar (resW d X.rank h.r) (L + 1))) × EuclideanSpace ℝ (Fin k))),
        W ∈ Ψ.source ∧ (∀ W' ∈ Ψ.source, AnalyticAt ℝ Ψ W') ∧ (∀ z ∈ Ψ.target, AnalyticAt ℝ Ψ.symm z) ∧
        (∀ W' ∈ Ψ.source, loss X Y W' = loss X Y W + 1 / 2 * ‖(Ψ W').1.1‖ ^ 2 -
          ip (rdiag _ _ h.s) (seg (fac (Ψ W').1.2) 0 (L + 1)) +
            1 / 2 * ip (seg (fac (Ψ W').1.2) 0 (L + 1)) (seg (fac (Ψ W').1.2) 0 (L + 1))) ∧
        ((Ψ W).1.1 = 0 ∧ seg (fac (Ψ W).1.2) 0 (L + 1) = 0) ∧
        ∀ W' ∈ Ψ.source, gradient (loss X Y) W' = 0 → (pre (X * h.O) (fac W') (L + 1)).rank = h.r →
          (Ψ W').1.1 = 0 ∧ seg (fac (Ψ W').1.2) 0 (L + 1) = 0 := by
  obtain ⟨h⟩ := exists_normalForm hcrit
  have hle := fun i j hj hj' => h.missed_le hL hpsd i j hj hj'
  exact ⟨h, h.rank_lt hcrit hpsd hnot, hle, factor_chart hL h hle⟩


end LinearFlow
