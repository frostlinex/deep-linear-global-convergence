module

public import LinearFlow.Rates.Cases
public import LinearFlow.Rates.Network
public import LinearFlow.Chart.Lemma71

/-!
# Proposition 10.1

The gradient inequality at the critical points of the loss, with the three exponents `1/2`, `1 - 1/N` and
`1 - 1/(2N)`. The parameters near a critical point are rotated into the slice of Section 8, so that ties need no
separate treatment.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp Asymptotics
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

/-! ### Orthogonal changes of `T` -/

section orth
variable {a b c e : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype e] [DecidableEq a] [DecidableEq b]
  [DecidableEq c] [DecidableEq e]

omit [DecidableEq a] in
theorem orth_eqs {A : Matrix a b ℝ} {B : Matrix c e ℝ} (hA : Aᵀ * A = 1) (hB : B * Bᵀ = 1) (T M : Matrix b c ℝ) (k : ℕ) :
    (A * T * B - A * M * B) * (A * T * B)ᵀ = A * ((T - M) * Tᵀ) * Aᵀ ∧
      (A * T * B)ᵀ * (A * T * B - A * M * B) = Bᵀ * (Tᵀ * (T - M)) * B ∧
      (A * T * B - A * M * B) * ((A * T * B)ᵀ * (A * T * B - A * M * B)) ^ k =
        A * ((T - M) * (Tᵀ * (T - M)) ^ k) * B := by
  have e0 : A * T * B - A * M * B = A * (T - M) * B := by rw [Matrix.mul_sub, Matrix.sub_mul]
  have e2 : (A * T * B)ᵀ * (A * T * B - A * M * B) = Bᵀ * (Tᵀ * (T - M)) * B := by
    rw [e0]
    calc (A * T * B)ᵀ * (A * (T - M) * B) = Bᵀ * Tᵀ * (Aᵀ * A) * (T - M) * B := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  refine ⟨?_, e2, ?_⟩
  · rw [e0]
    calc A * (T - M) * B * (A * T * B)ᵀ = A * (T - M) * (B * Bᵀ) * Tᵀ * Aᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hB, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  · induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.mul_one, e0]
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, e2, pow_succ]
      calc A * ((T - M) * (Tᵀ * (T - M)) ^ k) * B * (Bᵀ * (Tᵀ * (T - M)) * B)
          = A * ((T - M) * (Tᵀ * (T - M)) ^ k) * (B * Bᵀ) * (Tᵀ * (T - M)) * B := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hB, Matrix.mul_one]; simp only [Matrix.mul_assoc]

end orth

/-- A matrix of rank at most `r` whose upper left block of size `r` is invertible is determined by its first block
row and its first block column. -/
theorem schur_zero_of_rank_le {r bo bi : ℕ} {T : BM r bo bi} (h11 : T.toBlocks₁₁.det ≠ 0) (hr : T.rank ≤ r) :
    T.toBlocks₂₂ = T.toBlocks₂₁ * T.toBlocks₁₁⁻¹ * T.toBlocks₁₂ := by
  have hi1 : T.toBlocks₁₁⁻¹ * T.toBlocks₁₁ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h11)
  let A : Matrix (Fin r ⊕ Fin bo) (Fin r ⊕ Fin bo) ℝ :=
    Matrix.fromBlocks T.toBlocks₁₁⁻¹ 0 (-(T.toBlocks₂₁ * T.toBlocks₁₁⁻¹)) 1
  let B : Matrix (Fin r ⊕ Fin bi) (Fin r ⊕ Fin bi) ℝ := Matrix.fromBlocks 1 (-(T.toBlocks₁₁⁻¹ * T.toBlocks₁₂)) 0 1
  have h1 : A * T * B = Matrix.fromBlocks (Matrix.diagonal fun _ => (1:ℝ)) 0 0
      (T.toBlocks₂₂ - T.toBlocks₂₁ * T.toBlocks₁₁⁻¹ * T.toBlocks₁₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks T]
    simp only [A, B, Matrix.fromBlocks_toBlocks]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks T, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₁,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero,
      Matrix.neg_mul, Matrix.mul_neg, hi1, Matrix.diagonal_one]
    have e1 : T.toBlocks₂₁ * T.toBlocks₁₁⁻¹ * T.toBlocks₁₁ = T.toBlocks₂₁ := by rw [Matrix.mul_assoc, hi1, Matrix.mul_one]
    rw [e1]
    simp only [neg_add_cancel, Matrix.zero_mul, neg_zero, zero_add]
    congr 1; abel
  have h2 : (Matrix.fromBlocks (Matrix.diagonal fun _ : Fin r => (1:ℝ)) 0 0
      (T.toBlocks₂₂ - T.toBlocks₂₁ * T.toBlocks₁₁⁻¹ * T.toBlocks₁₂)).rank = r := by
    apply le_antisymm
    · rw [← h1]
      exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hr
    · let P : Matrix (Fin r) (Fin r ⊕ Fin bo) ℝ := Matrix.fromCols 1 0
      let R : Matrix (Fin r ⊕ Fin bi) (Fin r) ℝ := Matrix.fromRows 1 0
      have h3 : P * (Matrix.fromBlocks (Matrix.diagonal fun _ : Fin r => (1:ℝ)) 0 0
          (T.toBlocks₂₂ - T.toBlocks₂₁ * T.toBlocks₁₁⁻¹ * T.toBlocks₁₂)) * R = 1 := by
        rw [Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
        simp
      have := NormalForm.card_le_rank h3
      rwa [Fintype.card_fin] at this
  exact sub_eq_zero.1 (eq_zero_of_rank (σ := fun _ => 1) (fun _ => one_pos) h2)

variable {d : ℕ → ℕ} {L p : ℕ} {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ}
  {Wc : Point (nPar d (L + 1))}

/-- The factors are bounded near a point. -/
theorem exists_local_bound (Wc : Point (nPar d (L + 1))) :
    ∃ K : ℝ, ∀ᶠ W in 𝓝 Wc, ∀ i < L + 1, fn (fac W i) ≤ K := by
  refine ⟨‖Wc‖ + 1, ?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually_lt_const (lt_add_one ‖Wc‖)] with W hW i hi
  refine (Real.sqrt_le_iff.2 ⟨norm_nonneg W, ?_⟩).trans hW.le
  conv_rhs => rw [← vec_fac W]
  rw [← real_inner_self_eq_norm_sq, inner_vec]
  exact Finset.single_le_sum (f := fun i : Fin (L + 1) => ip (fac W i) (fac W i))
    (fun i _ => ip_self_nonneg _) (Finset.mem_univ (⟨i, hi⟩ : Fin (L + 1)))

/-- The equations of a critical point hold up to the size of the gradient. -/
theorem local_eqs (h : NormalForm X Y Wc) :
    OM (𝓝 Wc) (fun W => (pre (X * h.O) (fac W) (L + 1) - Y * h.O) * (pre (X * h.O) (fac W) (L + 1))ᵀ)
        (fun W => ‖gradient (loss X Y) W‖) ∧
      OM (𝓝 Wc) (fun W => (pre (X * h.O) (fac W) (L + 1))ᵀ * (pre (X * h.O) (fac W) (L + 1) - Y * h.O))
        (fun W => ‖gradient (loss X Y) W‖) ∧
      OM (𝓝 Wc) (fun W => (pre (X * h.O) (fac W) (L + 1) - Y * h.O) *
          ((pre (X * h.O) (fac W) (L + 1))ᵀ * (pre (X * h.O) (fac W) (L + 1) - Y * h.O)) ^ L)
        (fun W => ‖gradient (loss X Y) W‖ ^ (L + 1)) := by
  obtain ⟨R, hR⟩ := h.inj
  let Z : Matrix (Fin (d 0)) (Fin p) ℝ := Rᵀ * h.Oᵀ
  have hXZ : Xᵀ * Z = h.O * h.Oᵀ := by
    have e1 : Xᵀ = h.O * (X * h.O)ᵀ := by
      conv_lhs => rw [← h.row]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Xᵀ * Z = h.O * ((X * h.O)ᵀ * Rᵀ) * h.Oᵀ := by rw [e1]; simp only [Z, Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.transpose_mul, hR, Matrix.transpose_one, Matrix.mul_one]
  have hZ : (Xᵀ * Z)ᵀ = Xᵀ * Z := by rw [hXZ, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hZX : Xᵀ * Z * Xᵀ = Xᵀ := by
    have := congrArg Matrix.transpose h.row
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at this
    rw [hXZ, Matrix.mul_assoc]
    simpa only [Matrix.transpose_mul] using this
  obtain ⟨K, hK⟩ := exists_local_bound Wc
  have hpre : ∀ W : Point (nPar d (L + 1)), pre X (fac W) (L + 1) =
      (1 : Matrix (Fin (d (L + 1))) (Fin (d (L + 1))) ℝ) * pre (X * h.O) (fac W) (L + 1) * h.Oᵀ := fun W => by
    rw [Matrix.one_mul, pre, pre, Matrix.mul_assoc, h.row]
  have hY : Y * (Xᵀ * Z) = (1 : Matrix (Fin (d (L + 1))) (Fin (d (L + 1))) ℝ) * (Y * h.O) * h.Oᵀ := by rw [hXZ, Matrix.one_mul, Matrix.mul_assoc]
  have heq := fun W : Point (nPar d (L + 1)) => orth_eqs (A := (1 : Matrix (Fin (d (L + 1))) (Fin (d (L + 1))) ℝ))
    (B := h.Oᵀ) (by simp) (by rw [Matrix.transpose_transpose]; exact h.orthO) (pre (X * h.O) (fac W) (L + 1)) (Y * h.O) L
  -- the bounds before the change of the basis
  have hg0 : ∀ W : Point (nPar d (L + 1)), 0 ≤ ‖gradient (loss X Y) W‖ := fun W => norm_nonneg _
  have b1 : OM (𝓝 Wc) (fun W => (pre X (fac W) (L + 1) - Y * (Xᵀ * Z)) * (pre X (fac W) (L + 1))ᵀ)
      (fun W => ‖gradient (loss X Y) W‖) := by
    refine IsBigO.of_bound K ?_
    filter_upwards [hK] with W hW
    rw [Real.norm_eq_abs, abs_of_nonneg (fn_nonneg _), Real.norm_eq_abs, abs_of_nonneg (hg0 W), mul_comm]
    exact (approx_eqs hZ hZX hW).1
  have b2 : OM (𝓝 Wc) (fun W => (pre X (fac W) (L + 1))ᵀ * (pre X (fac W) (L + 1) - Y * (Xᵀ * Z)))
      (fun W => ‖gradient (loss X Y) W‖) := by
    refine IsBigO.of_bound (fn X * K * fn Z) ?_
    filter_upwards [hK] with W hW
    rw [Real.norm_eq_abs, abs_of_nonneg (fn_nonneg _), Real.norm_eq_abs, abs_of_nonneg (hg0 W)]
    exact (approx_eqs hZ hZX hW).2.1.trans (le_of_eq (by ring))
  have b3 : OM (𝓝 Wc) (fun W => (pre X (fac W) (L + 1) - Y * (Xᵀ * Z)) *
      ((pre X (fac W) (L + 1))ᵀ * (pre X (fac W) (L + 1) - Y * (Xᵀ * Z))) ^ L)
      (fun W => ‖gradient (loss X Y) W‖ ^ (L + 1)) := by
    refine IsBigO.of_bound (fn Z) ?_
    filter_upwards [hK] with W hW
    rw [Real.norm_eq_abs, abs_of_nonneg (fn_nonneg _), Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hg0 W) _), mul_comm]
    exact (approx_eqs hZ hZX hW).2.2
  refine ⟨?_, ?_, ?_⟩
  · refine b1.congr' (Eventually.of_forall fun W => ?_)
    rw [hpre, hY, (heq W).1, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  · refine (((OM.const h.Oᵀ).mul b2).mul (OM.const h.O)).congr' (Eventually.of_forall fun W => ?_) |>.mono ?_
    · rw [hpre, hY, (heq W).2.1, Matrix.transpose_transpose]
      calc _ = (h.Oᵀ * h.O) * ((pre (X * h.O) (fac W) (L + 1))ᵀ * (pre (X * h.O) (fac W) (L + 1) - Y * h.O)) *
            (h.Oᵀ * h.O) := by rw [h.orthO, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    · simpa using isBigO_refl (fun W => ‖gradient (loss X Y) W‖) (𝓝 Wc)
  · refine (b3.mul (OM.const h.O)).congr' (Eventually.of_forall fun W => ?_) |>.mono ?_
    · rw [hpre, hY, (heq W).2.2, Matrix.one_mul, Matrix.mul_assoc, h.orthO, Matrix.mul_one]
    · simpa using isBigO_refl (fun W => ‖gradient (loss X Y) W‖ ^ (L + 1)) (𝓝 Wc)

/-! ### The products in the bases of (7.4), rotated into the slice -/

section family
variable (h : NormalForm X Y Wc)

/-- The number of complementary directions on the output side and on the input side. -/
abbrev NormalForm.bo (h : NormalForm X Y Wc) : ℕ := resW d X.rank h.r (L + 1)
abbrev NormalForm.bi (h : NormalForm X Y Wc) : ℕ := resW d X.rank h.r 0

/-- The bases of (7.4), for the reduced network. -/
def NormalForm.Ur (h : NormalForm X Y Wc) : Matrix (Fin (redW d X.rank (L + 1))) (Fin h.r ⊕ Fin h.bo) ℝ := h.U
def NormalForm.Vr (h : NormalForm X Y Wc) : Matrix (Fin (redW d X.rank 0)) (Fin h.r ⊕ Fin h.bi) ℝ := h.V

/-- The product of the reduced network. -/
def NormalForm.pr (h : NormalForm X Y Wc) (W : Point (nPar d (L + 1))) :
    Matrix (Fin (redW d X.rank (L + 1))) (Fin (redW d X.rank 0)) ℝ := seg (fac (redL L (X * h.O) W)) 0 (L + 1)

theorem NormalForm.orthUr : h.Urᵀ * h.Ur = 1 := h.orthU
theorem NormalForm.orthUr' : h.Ur * h.Urᵀ = 1 := h.orthU'
theorem NormalForm.orthVr : h.Vrᵀ * h.Vr = 1 := h.orthV
theorem NormalForm.orthVr' : h.Vr * h.Vrᵀ = 1 := h.orthV'

theorem NormalForm.targetr : (redY (Y * h.O) : Matrix (Fin (redW d X.rank (L + 1))) (Fin (redW d X.rank 0)) ℝ) =
    h.Ur * blk h.bo h.bi h.σ h.s * h.Vrᵀ := h.target

theorem NormalForm.pr_self : h.pr Wc = h.Ur * blk₀ h.bo h.bi h.σ * h.Vrᵀ := (seg_redL (X * h.O) Wc).trans h.product

theorem local_eqs_pr :
    OM (𝓝 Wc) (fun W => (h.pr W - redY (Y * h.O)) * (h.pr W)ᵀ) (fun W => ‖gradient (loss X Y) W‖) ∧
      OM (𝓝 Wc) (fun W => (h.pr W)ᵀ * (h.pr W - redY (Y * h.O))) (fun W => ‖gradient (loss X Y) W‖) ∧
      OM (𝓝 Wc) (fun W => (h.pr W - redY (Y * h.O)) * ((h.pr W)ᵀ * (h.pr W - redY (Y * h.O))) ^ L)
        (fun W => ‖gradient (loss X Y) W‖ ^ (L + 1)) := by
  obtain ⟨g1, g2, g3⟩ := local_eqs h
  have e : ∀ W, h.pr W = (pre (X * h.O) (fac W) (L + 1) : Matrix (Fin (d (L + 1))) (Fin X.rank) ℝ) := fun W =>
    seg_redL (X * h.O) W
  refine ⟨?_, ?_, ?_⟩
  · simp only [e]; exact g1
  · simp only [e]; exact g2
  · simp only [e]; exact g3

/-- The loss in the bases of (7.4), after any rotation. -/
theorem loss_family (θ : Fin h.r × Fin h.bi → ℝ) (W : Point (nPar d (L + 1))) : loss X Y W =
    1 / 2 * ip (rotT h.σ h.s θ (h.Urᵀ * h.pr W * h.Vr) - blk h.bo h.bi h.σ h.s)
        (rotT h.σ h.s θ (h.Urᵀ * h.pr W * h.Vr) - blk h.bo h.bi h.σ h.s) +
      1 / 2 * ip (Y - Y * h.O * h.Oᵀ) (Y - Y * h.O * h.Oᵀ) := by
  rw [ip_rotT, loss_reduced Y h.orthO h.row W, h.targetr, loss_tb h.orthUr h.orthUr' h.orthVr h.orthVr']
  rfl

theorem ip_blk₀_sub {r bo bi : ℕ} (σ : Fin r → ℝ) (s : ℕ → ℝ) :
    ip (blk₀ bo bi σ - blk bo bi σ s) (blk₀ bo bi σ - blk bo bi σ s) = ip (rdiag bo bi s) (rdiag bo bi s) := by
  have e3 : blk₀ bo bi σ - blk bo bi σ s = Matrix.fromBlocks 0 0 0 (-rdiag bo bi s) := by
    ext (i | i) (j | j) <;> simp [blk₀, blk]
  rw [e3, ip_blocks]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₁,
    Matrix.toBlocks_fromBlocks₂₂, ip_zero_left, zero_add]
  rw [ip_neg_left, ip_comm, ip_neg_left, neg_neg]

/-- The products near a critical point, in the bases of (7.4) and rotated into the slice. -/
theorem exists_local_family (hL : 1 ≤ L) :
    ∃ T : Point (nPar d (L + 1)) → BM h.r h.bo h.bi,
      AMat T Wc ∧ T Wc = blk₀ h.bo h.bi h.σ ∧
      (∀ᶠ W in 𝓝 Wc, ∀ (i : Fin h.r) (j : ℕ) (ht : Tie h.bo h.bi h.σ h.s i j),
        T W (Sum.inr ⟨j, ht.2.1⟩) (Sum.inl i) + T W (Sum.inl i) (Sum.inr ⟨j, ht.1⟩) = 0) ∧
      OM (𝓝 Wc) (fun W => (T W - blk h.bo h.bi h.σ h.s) * (T W)ᵀ) (fun W => ‖gradient (loss X Y) W‖) ∧
      OM (𝓝 Wc) (fun W => (T W)ᵀ * (T W - blk h.bo h.bi h.σ h.s)) (fun W => ‖gradient (loss X Y) W‖) ∧
      OM (𝓝 Wc) (fun W => (T W - blk h.bo h.bi h.σ h.s) * ((T W)ᵀ * (T W - blk h.bo h.bi h.σ h.s)) ^ L)
        (fun W => ‖gradient (loss X Y) W‖ ^ (L + 1)) ∧
      (∀ W, loss X Y W - loss X Y Wc = 1 / 2 * ip (T W - blk h.bo h.bi h.σ h.s) (T W - blk h.bo h.bi h.σ h.s) -
        1 / 2 * ip (rdiag h.bo h.bi h.s) (rdiag h.bo h.bi h.s)) ∧
      ∀ W, (T W).rank = (pre (X * h.O) (fac W) (L + 1)).rank := by
  let P := redL (d := d) L (X * h.O)
  let T₁ : Point (nPar d (L + 1)) → BM h.r h.bo h.bi := fun W => h.Urᵀ * h.pr W * h.Vr
  have hT₁ : ∀ W, T₁ W = tb h.Ur h.Vr (P W) := fun W => rfl
  have hc : tb h.Ur h.Vr (P Wc) = blk₀ h.bo h.bi h.σ := by
    show h.Urᵀ * h.pr Wc * h.Vr = _
    rw [h.pr_self]
    calc h.Urᵀ * (h.Ur * blk₀ h.bo h.bi h.σ * h.Vrᵀ) * h.Vr = (h.Urᵀ * h.Ur) * blk₀ h.bo h.bi h.σ * (h.Vrᵀ * h.Vr) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h.orthUr, h.orthVr, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨τ, hτa, hτc, hτ, -, -⟩ := exists_angles (s := h.s) h.orthUr' h.orthVr' h.σ_pos hc
  have hPa : AnalyticAt ℝ P Wc := P.analyticAt Wc
  let θ : Point (nPar d (L + 1)) → (Fin h.r × Fin h.bi → ℝ) := fun W => τ (P W)
  have hθa : AnalyticAt ℝ θ Wc := AnalyticAt.comp (g := τ) hτa hPa
  let Co : Point (nPar d (L + 1)) → Matrix (Fin h.r ⊕ Fin h.bo) (Fin h.r ⊕ Fin h.bo) ℝ := fun W => cay (gen h.bo h.bo h.σ h.s (θ W))
  let Ci : Point (nPar d (L + 1)) → Matrix (Fin h.r ⊕ Fin h.bi) (Fin h.r ⊕ Fin h.bi) ℝ := fun W => cay (gen h.bo h.bi h.σ h.s (θ W))
  have hCo : AMat Co Wc := amat_cay _ hθa
  have hCi : AMat Ci Wc := amat_cay _ hθa
  let T : Point (nPar d (L + 1)) → BM h.r h.bo h.bi := fun W => rotT h.σ h.s (θ W) (T₁ W)
  let M := blk h.bo h.bi h.σ h.s
  have hblk : M = h.Urᵀ * redY (Y * h.O) * h.Vr := by
    rw [h.targetr]
    calc M = (h.Urᵀ * h.Ur) * M * (h.Vrᵀ * h.Vr) := by rw [h.orthUr, h.orthVr, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc, M]
  have hTrot : ∀ W, T W = (Co W)ᵀ * (h.Urᵀ * h.pr W * h.Vr) * Ci W := fun W => rfl
  have hMrot : ∀ W, M = (Co W)ᵀ * M * Ci W := fun W =>
    (cay_intertwine (gen_skew _ (θ W)) (gen_skew _ (θ W)) (gen_mul_blk (bo := h.bo) (σ := h.σ) (s := h.s) (θ W))).symm
  have hCo1 : ∀ W, ((Co W)ᵀ)ᵀ * (Co W)ᵀ = 1 := fun W => by
    rw [Matrix.transpose_transpose]; exact (cay_orth (gen_skew _ (θ W))).2
  have hCi1 : ∀ W, Ci W * (Ci W)ᵀ = 1 := fun W => (cay_orth (gen_skew _ (θ W))).2
  have heq1 := fun W => orth_eqs (A := h.Urᵀ) (B := h.Vr) (by rw [Matrix.transpose_transpose]; exact h.orthUr') h.orthVr'
    (h.pr W) (redY (Y * h.O)) L
  have heq2 := fun W => orth_eqs (A := (Co W)ᵀ) (B := Ci W) (hCo1 W) (hCi1 W) (h.Urᵀ * h.pr W * h.Vr) M L
  have hTM : ∀ W, T W - M = (Co W)ᵀ * (h.Urᵀ * h.pr W * h.Vr) * Ci W - (Co W)ᵀ * M * Ci W := fun W => by
    rw [← hTrot, ← hMrot]
  obtain ⟨g1, g2, g3⟩ := local_eqs_pr h
  have bdd : ∀ {a c : Type} [Fintype a] [Fintype c] {A : Point (nPar d (L + 1)) → Matrix a c ℝ}, AMat A Wc →
      OM (𝓝 Wc) A fun _ => 1 := fun hA => OM.of_entries fun i j => (hA i j).continuousAt.norm.isBoundedUnder_le.isBigO_one ℝ
  have hCo' := bdd hCo
  have hCi' := bdd hCi
  have hTc : T Wc = blk₀ h.bo h.bi h.σ := by
    show rotT h.σ h.s (τ (P Wc)) (tb h.Ur h.Vr (P Wc)) = _
    rw [← tb_rho hL h.orthUr h.orthVr (P Wc, τ (P Wc)), hτc]; exact hc
  refine ⟨T, ?_, hTc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hCo.transpose.mul (AMat.comp (f := P) (amat_tb (P Wc)) hPa)).mul hCi
  · have h1 : ∀ᶠ W in 𝓝 Wc, slc h.Ur h.Vr h.σ h.s (P W, τ (P W)) = 0 := (P.continuous.tendsto Wc).eventually hτ
    filter_upwards [h1] with W hW i j ht
    have h2 := congrFun hW (i, ⟨j, ht.1⟩)
    rw [slc_tie (q := (i, ⟨j, ht.1⟩)) ht] at h2
    exact h2
  · refine (((hCo'.transpose.mul (((OM.const h.Urᵀ).mul g1).mul (OM.const (h.Urᵀ)ᵀ))).mul hCo').congr'
      (Eventually.of_forall fun W => ?_)).mono ?_
    · show (T W - M) * (T W)ᵀ = _
      rw [hTM, hTrot, (heq2 W).1, Matrix.transpose_transpose, hblk, (heq1 W).1]
    · simpa using isBigO_refl (fun W => ‖gradient (loss X Y) W‖) (𝓝 Wc)
  · refine (((hCi'.transpose.mul (((OM.const h.Vrᵀ).mul g2).mul (OM.const h.Vr))).mul hCi').congr'
      (Eventually.of_forall fun W => ?_)).mono ?_
    · show (T W)ᵀ * (T W - M) = _
      rw [hTM, hTrot, (heq2 W).2.1, hblk, (heq1 W).2.1]
    · simpa using isBigO_refl (fun W => ‖gradient (loss X Y) W‖) (𝓝 Wc)
  · refine (((hCo'.transpose.mul (((OM.const h.Urᵀ).mul g3).mul (OM.const h.Vr))).mul hCi').congr'
      (Eventually.of_forall fun W => ?_)).mono ?_
    · show (T W - M) * ((T W)ᵀ * (T W - M)) ^ L = _
      rw [hTM, hTrot, (heq2 W).2.2, hblk, (heq1 W).2.2]
    · simpa using isBigO_refl (fun W => ‖gradient (loss X Y) W‖ ^ (L + 1)) (𝓝 Wc)
  · intro W
    have e1 := loss_family h (θ W) W
    have e2 := loss_family h (θ Wc) Wc
    have e3 : rotT h.σ h.s (θ Wc) (h.Urᵀ * h.pr Wc * h.Vr) = blk₀ h.bo h.bi h.σ := hTc
    rw [e3, ip_blk₀_sub] at e2
    rw [e1, e2]
    show _ = 1 / 2 * ip (T W - M) (T W - M) - _
    ring
  · intro W
    show (rotT h.σ h.s (θ W) (T₁ W)).rank = _
    rw [rank_rotT]
    exact (rank_tb h.orthUr' h.orthVr' (P W)).trans (congrArg Matrix.rank (seg_redL (X * h.O) W))

end family

end LinearFlow
