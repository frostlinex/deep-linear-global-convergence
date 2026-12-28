module

public import LinearFlow.Chart.Svd
public import LinearFlow.Chart.Directions
public import LinearFlow.Network.Critical

/-!
# The reduction (7.2), (7.3)

The loss depends on the first factor `W₁` only through `W₁ X̃`, where `X̃ = X O` and the columns of `O` are an
orthonormal basis of the row space of `X`. Up to a constant it is the loss of a network without data matrix.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ} {L p : ℕ}

/-- An orthonormal basis of the row space of `X`, and a left inverse of `X̃ = X O`. -/
theorem exists_row_basis {q : ℕ} (X : Matrix (Fin q) (Fin p) ℝ) :
    ∃ (O : Matrix (Fin p) (Fin X.rank) ℝ) (K : Matrix (Fin X.rank) (Fin q) ℝ), Oᵀ * O = 1 ∧ X * O * Oᵀ = X ∧
      K * (X * O) = 1 := by
  obtain ⟨r, hrp, hrq, U, V, σ, s, hU, -, hV, -, hσ, -, -, hX, -⟩ :=
    exists_normal_bases (T := X) (M := X) (by simp) (by simp)
  let S : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal σ
  let S' : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun i => (σ i)⁻¹
  have hS : S' * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hσ i).ne'
  have horthU : U.toCols₁ᵀ * U.toCols₁ = 1 := by
    ext i j; exact congrFun (congrFun hU (Sum.inl i)) (Sum.inl j) |>.trans (by simp [Matrix.one_apply])
  have horthV : V.toCols₁ᵀ * V.toCols₁ = 1 := by
    ext i j; exact congrFun (congrFun hV (Sum.inl i)) (Sum.inl j) |>.trans (by simp [Matrix.one_apply])
  have hX' : X = U.toCols₁ * S * V.toCols₁ᵀ := by
    conv_lhs => rw [hX]
    ext i j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply, blk₀, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, zero_mul]
    rfl
  have hXO : X * V.toCols₁ = U.toCols₁ * S := by
    conv_lhs => rw [hX']
    rw [Matrix.mul_assoc, horthV, Matrix.mul_one]
  have hK : S' * U.toCols₁ᵀ * (X * V.toCols₁) = 1 := by
    rw [hXO]
    calc S' * U.toCols₁ᵀ * (U.toCols₁ * S) = S' * (U.toCols₁ᵀ * U.toCols₁) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [horthU, Matrix.mul_one, hS]
  have hXOO : X * V.toCols₁ * V.toCols₁ᵀ = X := by rw [hXO]; exact hX'.symm
  have hrank : X.rank = r := by
    apply le_antisymm
    · rw [← hXOO]
      exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_width _).trans le_rfl)
    · have h1 : (1 : Matrix (Fin r) (Fin r) ℝ).rank = r := by rw [Matrix.rank_one, Fintype.card_fin]
      rw [← hK] at h1
      calc r = _ := h1.symm
        _ ≤ (X * V.toCols₁).rank := Matrix.rank_mul_le_right _ _
        _ ≤ X.rank := Matrix.rank_mul_le_left _ _
  subst hrank
  exact ⟨V.toCols₁, S' * U.toCols₁ᵀ, horthV, hXOO, hK⟩

/-- The widths of the reduced network. -/
def redW (d : ℕ → ℕ) (ρ : ℕ) : ℕ → ℕ
  | 0 => ρ
  | i + 1 => d (i + 1)

/-- The factors of the reduced network: `W₁` is replaced by `W₁ X̃`. -/
def redA {ρ : ℕ} (Xt : Matrix (Fin (d 0)) (Fin ρ) ℝ) (A : Chain d) : Chain (redW d ρ)
  | 0 => (A 0 * Xt : Matrix (Fin (d 1)) (Fin ρ) ℝ)
  | i + 1 => A (i + 1)

theorem seg_redA {ρ : ℕ} (Xt : Matrix (Fin (d 0)) (Fin ρ) ℝ) (A : Chain d) (l : ℕ) :
    seg (redA Xt A) 0 (l + 1) = (pre Xt A (l + 1) : Matrix (Fin (d (l + 1))) (Fin ρ) ℝ) := by
  induction l with
  | zero =>
    rw [seg_succ _ le_rfl, seg_self, pre_succ, pre_zero]
    exact Matrix.mul_one _
  | succ l ih =>
    rw [seg_succ _ (Nat.zero_le _), ih]
    exact (pre_succ (X := Xt) (A := A) (l + 1)).symm

/-- The linear map from the parameters to the parameters of the reduced network. -/
def redL (L : ℕ) {ρ : ℕ} (Xt : Matrix (Fin (d 0)) (Fin ρ) ℝ) :
    Point (nPar d (L + 1)) →L[ℝ] Point (nPar (redW d ρ) (L + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W => vec (L + 1) (redA Xt (fac W))
      map_add' := fun W W' => by
        rw [← vec_add]
        refine ext_idx fun i hi a c => ?_
        rw [vec_apply _ hi, vec_apply _ hi]
        have h : ∀ j < L + 1, fac (W + W') j = fac W j + fac W' j := fun j hj => by
          have := fac_add_smul W (fac W') 1 hj
          rwa [one_smul, vec_fac, one_smul] at this
        cases i with
        | zero =>
          show (fac (W + W') 0 * Xt) a c = (fac W 0 * Xt + fac W' 0 * Xt) a c
          rw [h 0 hi, Matrix.add_mul]
        | succ i =>
          show fac (W + W') (i + 1) a c = (fac W (i + 1) + fac W' (i + 1)) a c
          rw [h _ hi]
      map_smul' := fun t W => by
        rw [RingHom.id_apply, ← vec_smul]
        refine ext_idx fun i hi a c => ?_
        rw [vec_apply _ hi, vec_apply _ hi]
        cases i with
        | zero =>
          show (fac (t • W) 0 * Xt) a c = (t • (fac W 0 * Xt)) a c
          rw [fac_smul, Matrix.smul_mul]
        | succ i =>
          show fac (t • W) (i + 1) a c = (t • fac W (i + 1)) a c
          rw [fac_smul] }

theorem redL_apply {ρ : ℕ} (Xt : Matrix (Fin (d 0)) (Fin ρ) ℝ) (W : Point (nPar d (L + 1))) :
    redL L Xt W = vec (L + 1) (redA Xt (fac W)) := rfl

theorem redL_surjective {ρ : ℕ} {Xt : Matrix (Fin (d 0)) (Fin ρ) ℝ} {K : Matrix (Fin ρ) (Fin (d 0)) ℝ} (hK : K * Xt = 1) :
    Function.Surjective (redL (d := d) L Xt) := by
  intro w
  let A : Chain d := fun i => match i with
    | 0 => (show Matrix (Fin (d 1)) (Fin ρ) ℝ from fac w 0) * K
    | i + 1 => fac w (i + 1)
  refine ⟨vec (L + 1) A, ?_⟩
  rw [redL_apply]
  conv_rhs => rw [← vec_fac w]
  refine ext_idx fun i hi a c => ?_
  rw [vec_apply _ hi, vec_apply _ hi]
  cases i with
  | zero =>
    show (fac (vec (L + 1) A) 0 * Xt) a c = fac w 0 a c
    rw [fac_vec _ hi]
    show ((show Matrix (Fin (d 1)) (Fin ρ) ℝ from fac w 0) * K * Xt) a c = _
    rw [Matrix.mul_assoc, hK, Matrix.mul_one]
  | succ i =>
    show fac (vec (L + 1) A) (i + 1) a c = fac w (i + 1) a c
    rw [fac_vec _ hi]

/-- The product of the reduced network is `Π̃ = Π(W) X̃`. -/
theorem seg_redL {ρ : ℕ} (Xt : Matrix (Fin (d 0)) (Fin ρ) ℝ) (W : Point (nPar d (L + 1))) :
    seg (fac (redL L Xt W)) 0 (L + 1) = (pre Xt (fac W) (L + 1) : Matrix (Fin (d (L + 1))) (Fin ρ) ℝ) := by
  rw [redL_apply, seg_congr (fun _ _ hi => fac_vec _ hi) (Nat.zero_le _), seg_redA]

/-- The target of the reduced network, `M = Y O`. -/
def redY {L ρ : ℕ} (M : Matrix (Fin (d (L + 1))) (Fin ρ) ℝ) :
    Matrix (Fin (redW d ρ (L + 1))) (Fin (redW d ρ 0)) ℝ := M

/-- **(7.3)** The loss is the loss of the reduced network plus a constant. -/
theorem loss_reduced {ρ : ℕ} {X : Matrix (Fin (d 0)) (Fin p) ℝ} (Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ)
    {O : Matrix (Fin p) (Fin ρ) ℝ} (hO : Oᵀ * O = 1) (hX : X * O * Oᵀ = X) (W : Point (nPar d (L + 1))) :
    loss X Y W = loss (d := redW d ρ) (N := L + 1) 1 (redY (Y * O)) (redL L (X * O) W) +
      1 / 2 * ip (Y - Y * O * Oᵀ) (Y - Y * O * Oᵀ) := by
  set Q : Matrix (Fin (d (L + 1))) (Fin ρ) ℝ := pre (X * O) (fac W) (L + 1) - Y * O with hQ
  have h1 : pre X (fac W) (L + 1) - Y = Q * Oᵀ - (Y - Y * O * Oᵀ) := by
    rw [hQ, Matrix.sub_mul]
    have : pre X (fac W) (L + 1) = pre (X * O) (fac W) (L + 1) * Oᵀ := by
      rw [pre, pre, Matrix.mul_assoc, hX]
    rw [this]; abel
  have h2 : ip (Q * Oᵀ) (Y - Y * O * Oᵀ) = 0 := by
    rw [ip_mul_right, Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_assoc (Y * O), hO, Matrix.mul_one, sub_self,
      ip_zero_right]
  have h3 : ip (Q * Oᵀ) (Q * Oᵀ) = ip Q Q := by
    rw [ip_mul_right, Matrix.transpose_transpose, Matrix.mul_assoc, hO, Matrix.mul_one]
  have h4 : loss (d := redW d ρ) (N := L + 1) 1 (redY (Y * O)) (redL L (X * O) W) =
      1 / 2 * ip Q Q := by
    rw [loss, pre_one, seg_redL]; rfl
  rw [h4, loss, h1]
  generalize Y - Y * O * Oᵀ = R at h2
  rw [ip_sub_left, ip_sub_right, ip_sub_right, h2, h3, ip_comm R (Q * Oᵀ), h2]
  ring

end LinearFlow
