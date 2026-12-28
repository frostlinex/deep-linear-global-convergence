module

public import LinearFlow.Rates.Gradient

/-!
# Proposition 10.1, the gradient inequality

At every critical point the inequality `|∇F| ≥ c |F - F(W_c)|^θ` holds with `θ = 1/2` if the rank `r` of `Π(W_c) X`
equals `r_max`, with `θ = 1 - 1/N` if `r_M = min(r_X, d_N)`, and with `θ = 1 - 1/(2N)` in all cases. Here `N = L + 1`.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp Asymptotics
open DefinableGradient

noncomputable section
namespace LinearFlow

/-- The gradient inequality at the point `y` with the exponent `θ`. -/
def GradIneq {n : ℕ} (F : Point n → ℝ) (y : Point n) (θ : ℝ) : Prop :=
  ∃ c > 0, ∀ᶠ x in 𝓝 y, c * |F x - F y| ^ θ ≤ ‖gradient F x‖

/-- From `F - F y = O(u^m)` and `|∇F| = u^k` to the exponent `k / m`. -/
theorem gradIneq_of_isBigO {n : ℕ} {F : Point n → ℝ} {y : Point n} {u : Point n → ℝ} (hu0 : ∀ x, 0 ≤ u x) {m k : ℕ}
    (hm : 0 < m) (h : (fun x => F x - F y) =O[𝓝 y] fun x => u x ^ m) (hk : ∀ x, u x ^ k = ‖gradient F x‖) :
    GradIneq F y ((k : ℝ) / m) := by
  obtain ⟨C, hC, hb⟩ := h.exists_pos
  refine ⟨(C ^ ((k : ℝ) / m))⁻¹, by positivity, ?_⟩
  filter_upwards [hb.bound] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hu0 x) _)] at hx
  rw [inv_mul_le_iff₀ (by positivity), ← hk x]
  have h1 : (u x ^ m) ^ ((k : ℝ) / m) = u x ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hu0 x), mul_div_cancel₀ _ (by positivity), Real.rpow_natCast]
  calc |F x - F y| ^ ((k : ℝ) / m) ≤ (C * u x ^ m) ^ ((k : ℝ) / m) :=
        Real.rpow_le_rpow (abs_nonneg _) hx (by positivity)
    _ = C ^ ((k : ℝ) / m) * u x ^ k := by rw [Real.mul_rpow hC.le (pow_nonneg (hu0 x) _), h1]

/-- Products of rectangular diagonal matrices. -/
theorem rdiag_mul_rdiag {a b : ℕ} {s s' : ℕ → ℝ} (hab : a ≤ b) (h : ∀ j < a, s j * s' j = 1) :
    rdiag a b s * rdiag b a s' = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.val, i.2.trans_le hab⟩]
  · show (if i.val = i.val then s i.val else 0) * (if i.val = j.val then s' j.val else 0) = _
    rw [ite_eq_left rfl]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, h _ i.2, Matrix.one_apply_eq]
    · rw [ite_eq_right fun hh => hij (Fin.ext hh), mul_zero, Matrix.one_apply_ne hij]
  · intro k _ hk
    have : i.val ≠ k.val := fun hh => hk (Fin.ext hh.symm)
    simp only [rdiag, Matrix.of_apply, ite_eq_right this, zero_mul]
  · simp

variable {d : ℕ → ℕ} {L p : ℕ} {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ}
  {Wc : Point (nPar d (L + 1))}

/-- If `r_M = min(r_X, d_N)`, all missed singular values are positive. -/
theorem NormalForm.missed_ne_zero (h : NormalForm X Y Wc) (hM : min X.rank (d (L + 1)) ≤ (Y * Xᵀ).rank) {j : ℕ}
    (hj : j < X.rank - h.r) (hj' : j < d (L + 1) - h.r) : h.s j ≠ 0 := by
  refine ((h.missed_pos_iff hj hj').2 ?_).ne'
  rcases min_le_iff.1 hM with h1 | h1 <;> omega

/-- The ranks of `Π(W) X` and of `Π̃` agree. -/
theorem NormalForm.rank_eq (h : NormalForm X Y Wc) (W : Point (nPar d (L + 1))) :
    (pre (X * h.O) (fac W) (L + 1)).rank = (pre X (fac W) (L + 1)).rank := by
  apply le_antisymm
  · have : pre (X * h.O) (fac W) (L + 1) = pre X (fac W) (L + 1) * h.O := by rw [pre, pre, Matrix.mul_assoc]
    rw [this]; exact Matrix.rank_mul_le_left _ _
  · have : pre X (fac W) (L + 1) = pre (X * h.O) (fac W) (L + 1) * h.Oᵀ := by rw [pre, pre, Matrix.mul_assoc, h.row]
    rw [this]; exact Matrix.rank_mul_le_left _ _

/-- **Proposition 10.1, first case.** If the rank `r` of `Π(W_c) X` is `r_max = min(r_X, d_1, …, d_N)`, the exponent is
`1/2`. -/
theorem gradient_inequality_max (hL : 1 ≤ L) (hcrit : gradient (loss X Y) Wc = 0)
    (hr : X.rank ≤ (pre X (fac Wc) (L + 1)).rank ∨ ∃ i, 1 ≤ i ∧ i ≤ L + 1 ∧ d i ≤ (pre X (fac Wc) (L + 1)).rank) :
    GradIneq (loss X Y) Wc (1 / 2) := by
  obtain ⟨h⟩ := exists_normalForm hcrit
  have hrr : (pre X (fac Wc) (L + 1)).rank = h.r := by rw [← h.rank_eq, h.rank_product]
  rw [hrr] at hr
  obtain ⟨T, hTa, hTc, hsl, g1, g2, -, hloss, hrank⟩ := exists_local_family h hL
  let g : Point (nPar d (L + 1)) → ℝ := fun W => ‖gradient (loss X Y) W‖
  have hg : g =O[𝓝 Wc] fun _ => (1:ℝ) :=
    ((analytic_gradient analytic_loss Wc (mem_univ _)).continuousAt.norm.norm).isBoundedUnder_le.isBigO_one ℝ
  have hT : ∀ i j, Tendsto (fun W => T W i j) (𝓝 Wc) (𝓝 (blk₀ h.bo h.bi h.σ i j)) := fun i j => by
    have := (hTa i j).continuousAt.tendsto
    rwa [hTc] at this
  have hD := fitted_isBigO h.σ_pos h.s_nonneg hT hsl g1 g2
  -- the upper left block is invertible near the critical point
  have h11 : AMat (fun W => (T W).toBlocks₁₁) Wc := fun i j => hTa (Sum.inl i) (Sum.inl j)
  have hdet : ((T Wc).toBlocks₁₁).det ≠ 0 := by
    have : (T Wc).toBlocks₁₁ = Matrix.diagonal h.σ := by rw [hTc]; rfl
    rw [this, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => (h.σ_pos i).ne'
  have hR : OM (𝓝 Wc) (fun W => (T W).toBlocks₁₁⁻¹) fun _ => 1 :=
    OM.of_entries fun i j => ((h11.inv hdet) i j).continuousAt.norm.isBoundedUnder_le.isBigO_one ℝ
  -- the rank cannot exceed `r`
  have hle : ∀ W, (T W).rank ≤ h.r := fun W => by
    rw [hrank]
    rcases hr with hr | ⟨i, -, hi, hr⟩
    · exact (Matrix.rank_le_width _).trans hr
    · rw [← suf_mul_pre hi]
      exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)).trans hr
  have hschur : ∀ᶠ W in 𝓝 Wc, (T W).toBlocks₂₂ = (T W).toBlocks₂₁ * (T W).toBlocks₁₁⁻¹ * (T W).toBlocks₁₂ := by
    filter_upwards [h11.det.continuousAt.eventually_ne hdet] with W hW
    exact schur_zero_of_rank_le hW (hle W)
  have hO := dev_of_full_rank (s := h.s) hg hR hschur hD
  have hO' : (fun W => loss X Y W - loss X Y Wc) =O[𝓝 Wc] fun W => g W ^ 2 :=
    (hO.congr_left fun W => (hloss W).symm).trans ((isBigO_refl _ _).congr_left fun W => sq (g W))
  have := gradIneq_of_isBigO (u := g) (fun W => norm_nonneg _) (m := 2) (k := 1) two_pos hO' fun W => pow_one _
  simpa using this

/-- **Proposition 10.1, second case.** If `r_M = rank(Y Xᵀ)` equals `min(r_X, d_N)`, the exponent is `1 - 1/N`. -/
theorem gradient_inequality_data (hL : 1 ≤ L) (hcrit : gradient (loss X Y) Wc = 0)
    (hM : min X.rank (d (L + 1)) ≤ (Y * Xᵀ).rank) : GradIneq (loss X Y) Wc (1 - 1 / ((L + 1 : ℕ) : ℝ)) := by
  obtain ⟨h⟩ := exists_normalForm hcrit
  obtain ⟨T, hTa, hTc, hsl, g1, g2, g3, hloss, -⟩ := exists_local_family h hL
  have hL0 : L ≠ 0 := by omega
  let u : Point (nPar d (L + 1)) → ℝ := fun W => ‖gradient (loss X Y) W‖ ^ ((L : ℝ)⁻¹)
  have hu0 : ∀ W, 0 ≤ u W := fun W => Real.rpow_nonneg (norm_nonneg _) _
  have huL : ∀ W, u W ^ L = ‖gradient (loss X Y) W‖ := fun W => Real.rpow_inv_natCast_pow (norm_nonneg _) hL0
  have hu : Tendsto u (𝓝 Wc) (𝓝 0) := by
    have h1 := (analytic_gradient (analytic_loss (X := X) (Y := Y)) Wc (mem_univ _)).continuousAt.norm.tendsto
    rw [hcrit, norm_zero] at h1
    have h2 := h1.rpow_const (p := (L : ℝ)⁻¹) (Or.inr (by positivity))
    rwa [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hL0))] at h2
  have hT : ∀ i j, Tendsto (fun W => T W i j) (𝓝 Wc) (𝓝 (blk₀ h.bo h.bi h.σ i j)) := fun i j => by
    have := (hTa i j).continuousAt.tendsto
    rwa [hTc] at this
  have hD := fitted_isBigO h.σ_pos h.s_nonneg hT hsl g1 g2
  simp only [← huL] at hD g1 g2 g3
  have hs : ∀ j, j < h.bi → j < h.bo → h.s j ≠ 0 := fun j hj hj' => h.missed_ne_zero hM hj hj'
  have hO : (fun W => loss X Y W - loss X Y Wc) =O[𝓝 Wc] fun W => u W ^ (L + 1) := by
    rcases le_total h.bi h.bo with hb | hb
    · have hN : rdiag h.bi h.bo (fun j => (h.s j)⁻¹) * rdiag h.bo h.bi h.s = 1 :=
        rdiag_mul_rdiag hb fun j hj => inv_mul_cancel₀ (hs j hj (hj.trans_le hb))
      exact (dev_of_left_inverse hL hN hu0 hu (fun i j => hT (Sum.inr i) (Sum.inr j)) hD g1 g2 g3).congr_left
        fun W => (hloss W).symm
    · have hN : rdiag h.bo h.bi h.s * rdiag h.bi h.bo (fun j => (h.s j)⁻¹) = 1 :=
        rdiag_mul_rdiag hb fun j hj => mul_inv_cancel₀ (hs j (hj.trans_le hb) hj)
      exact (dev_of_right_inverse hL hN hu0 hu (fun i j => hT (Sum.inr i) (Sum.inr j)) hD g1 g2 g3).congr_left
        fun W => (hloss W).symm
  have h1 := gradIneq_of_isBigO hu0 (Nat.succ_pos L) hO huL
  have e : (1 - 1 / ((L + 1 : ℕ) : ℝ)) = (L : ℝ) / ((L + 1 : ℕ) : ℝ) := by
    have : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff this, sub_mul, one_div, inv_mul_cancel₀ this]; push_cast; ring
  rw [e]; exact h1

/-- **Proposition 10.1**, the gradient inequality with the three exponents. Here `N = L + 1`, the number `r` is the rank
of `Π(W_c) X`, `r_X = rank X` and `r_M = rank(Y Xᵀ)`. The first two exponents are smaller, so they give more. -/
theorem gradient_inequality (hL : 1 ≤ L) (X : Matrix (Fin (d 0)) (Fin p) ℝ) (Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ)
    (hcrit : gradient (loss X Y) Wc = 0) :
    ((X.rank ≤ (pre X (fac Wc) (L + 1)).rank ∨ ∃ i, 1 ≤ i ∧ i ≤ L + 1 ∧ d i ≤ (pre X (fac Wc) (L + 1)).rank) →
      GradIneq (loss X Y) Wc (1 / 2)) ∧
    (min X.rank (d (L + 1)) ≤ (Y * Xᵀ).rank → GradIneq (loss X Y) Wc (1 - 1 / ((L + 1 : ℕ) : ℝ))) ∧
    GradIneq (loss X Y) Wc (1 - 1 / (2 * ((L + 1 : ℕ) : ℝ))) := by
  refine ⟨gradient_inequality_max hL hcrit, gradient_inequality_data hL hcrit, ?_⟩
  have h := gradient_inequality_general hL X Y hcrit
  have e : (1 - 1 / (2 * ((L + 1 : ℕ) : ℝ))) = ((2 * L + 1 : ℕ) : ℝ) / ((2 * L + 2 : ℕ) : ℝ) := by
    push_cast
    have : (L : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [e]; exact h


end LinearFlow
