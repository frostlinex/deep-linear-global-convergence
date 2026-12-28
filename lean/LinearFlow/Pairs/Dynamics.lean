module

public import LinearFlow.Pairs.Coding
public import LinearFlow.Pairs.Cone

/-!
# Equation (5.4): the dynamics of the difference of two solutions with common divisors
-/

@[expose] public section


open Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {n : ℕ} {F : Point n → ℝ} {O : Set (Point n)} {D : FrameData n}

/-- The coordinates `y` of a solution, with divisors taken from a curve. -/
def ycurve (F : Point n → ℝ) (D : FrameData n) (ι : Fin n → ℝ) (lam : Fin n → ℝ → ℝ) (x : ℝ → Point n)
    (s : ℝ) : Point n := yval F D (Real.exp s, muCurve ι lam s) (logTime x s)

/-- The vector `w` of a solution, with divisors taken from a curve. -/
def wcurve (F : Point n → ℝ) (D : FrameData n) (ι : Fin n → ℝ) (lam : Fin n → ℝ → ℝ) (x : ℝ → Point n)
    (s : ℝ) : Point n := wval F D (Real.exp s, muCurve ι lam s) (logTime x s)

/-- `(log α_j)'`. -/
def slopeSum (d : Fin n → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, if h : i < n then d ⟨i, h⟩ else 0

theorem abs_slopeSum_le {d : Fin n → ℝ} (hd : ∀ i, |d i| ≤ 3) (j : ℕ) : |slopeSum d j| ≤ 3 * j := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range j, |if h : i < n then d ⟨i, h⟩ else 0| ≤ ∑ _i ∈ Finset.range j, (3:ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with h
        · exact hd _
        · norm_num
    _ = 3 * j := by simp [mul_comm]

theorem divs_curve_deriv {ι : Fin n → ℝ} {lam : Fin n → ℝ → ℝ} {d : Fin n → ℝ} {s : ℝ}
    (hd : ∀ i, HasDerivWithinAt (lam i) (d i) (Ici s) s) (j : ℕ) :
    HasDerivWithinAt (fun s => divs (extD (muCurve ι lam s)) j)
      (slopeSum d j * divs (extD (muCurve ι lam s)) j) (Ici s) s := by
  induction j with
  | zero => simpa [divs, slopeSum] using hasDerivWithinAt_const s (Ici s) (1:ℝ)
  | succ j ih =>
    have h1 : HasDerivWithinAt (fun s => extD (muCurve ι lam s) j)
        ((if h : j < n then d ⟨j, h⟩ else 0) * extD (muCurve ι lam s) j) (Ici s) s := by
      by_cases h : j < n
      · simp only [extD, h, dite_true, muCurve]
        refine ((hd ⟨j, h⟩).exp.const_mul (ι ⟨j, h⟩)).congr_deriv ?_
        ring
      · simp only [extD, h, dite_false, zero_mul]
        exact hasDerivWithinAt_const s (Ici s) (1:ℝ)
    have h2 : ∀ r, divs (extD (muCurve ι lam r)) (j + 1) =
        divs (extD (muCurve ι lam r)) j * extD (muCurve ι lam r) j := fun r => Finset.prod_range_succ _ _
    simp only [h2]
    refine (ih.fun_mul h1).congr_deriv ?_
    have h3 : slopeSum d (j + 1) = slopeSum d j + if h : j < n then d ⟨j, h⟩ else 0 :=
      Finset.sum_range_succ _ _
    rw [h3]; ring

theorem divs_curve_pos {ι : Fin n → ℝ} (hι : ∀ i, 0 < ι i) (lam : Fin n → ℝ → ℝ) (s : ℝ) (j : ℕ) :
    0 < divs (extD (muCurve ι lam s)) j := by
  refine Finset.prod_pos fun i _ => ?_
  unfold extD
  split_ifs
  · exact mul_pos (hι _) (Real.exp_pos _)
  · exact one_pos

/-- `y_i' = w_i - (log α_i)' y_i` along a solution, as a right derivative. -/
theorem ycurve_deriv (hF : AnalyticOnNhd ℝ F O) {x : ℝ → Point n} (hx : IsFlowLine F O x)
    {ι : Fin n → ℝ} (hι : ∀ i, 0 < ι i) {lam : Fin n → ℝ → ℝ} {d : Fin n → ℝ} {s : ℝ} (hs : 0 < s)
    (hd : ∀ i, HasDerivWithinAt (lam i) (d i) (Ici s) s) :
    HasDerivWithinAt (ycurve F D ι lam x)
      (wcurve F D ι lam x s - toLp 2 fun a => slopeSum d (D.blk a) * ycurve F D ι lam x s a) (Ici s) s := by
  have h1 : HasDerivWithinAt (fun s => (ycurve F D ι lam x s).ofLp)
      (wcurve F D ι lam x s - toLp 2 fun a => slopeSum d (D.blk a) * ycurve F D ι lam x s a).ofLp
      (Ici s) s := by
    refine hasDerivWithinAt_pi.2 fun a => ?_
    have h2 := ((innerSL ℝ (D.U a)).hasFDerivAt (x := jet F (D.blk a) (state x s))).comp_hasDerivWithinAt s
      ((hx.jet_deriv hF (D.blk a) hs).hasDerivWithinAt (s := Ici s))
    have h3 := divs_curve_deriv (ι := ι) hd (D.blk a)
    have h4 := (divs_curve_pos hι lam s (D.blk a)).ne'
    refine (h2.fun_div h3 h4).congr_deriv ?_
    show (⟪D.U a, jet F (D.blk a + 1) (state x s)⟫ * divs (extD (muCurve ι lam s)) (D.blk a) -
      ⟪D.U a, jet F (D.blk a) (state x s)⟫ *
        (slopeSum d (D.blk a) * divs (extD (muCurve ι lam s)) (D.blk a))) /
      divs (extD (muCurve ι lam s)) (D.blk a) ^ 2 =
      ⟪D.U a, jet F (D.blk a + 1) (state x s)⟫ / divs (extD (muCurve ι lam s)) (D.blk a) -
      slopeSum d (D.blk a) *
        (⟪D.U a, jet F (D.blk a) (state x s)⟫ / divs (extD (muCurve ι lam s)) (D.blk a))
    field_simp
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.hasFDerivAt
    ).comp_hasDerivWithinAt s h1

theorem ycurve_continuousOn (hF : AnalyticOnNhd ℝ F O) {x : ℝ → Point n} (hx : IsFlowLine F O x)
    {ι : Fin n → ℝ} (hι : ∀ i, 0 < ι i) {lam : Fin n → ℝ → ℝ} (hlam : ∀ i, Continuous (lam i))
    {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) : ContinuousOn (ycurve F D ι lam x) (Icc s₀ s₁) := by
  have h1 : ContinuousOn (fun s => (ycurve F D ι lam x s).ofLp) (Icc s₀ s₁) := by
    refine continuousOn_pi.2 fun a s hs => ?_
    have h2 : ContinuousAt (fun s => ⟪D.U a, jet F (D.blk a) (state x s)⟫) s :=
      continuousAt_const.inner (hx.jet_deriv hF (D.blk a) (hs₀.trans_le hs.1)).continuousAt
    have h3 : Continuous fun s => divs (extD (muCurve ι lam s)) (D.blk a) := by
      refine continuous_finsetProd _ fun i _ => ?_
      unfold extD muCurve
      by_cases h : i < n
      · simp only [h, dite_true]
        exact continuous_const.mul (Real.continuous_exp.comp (hlam _))
      · simp only [h, dite_false]; exact continuous_const
    exact (h2.div h3.continuousAt (divs_curve_pos hι lam s (D.blk a)).ne').continuousWithinAt
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn h1

/-- **Equation (5.4)** from Lemma 5.1. The derivative of the divisors is absorbed by the lower
bound `B` for the scales, `3n/B ≤ ε/2`. -/
theorem pairDyn_of_pairEst (hF : AnalyticOnNhd ℝ F O) {x x' : ℝ → Point n} (hx : IsFlowLine F O x)
    (hx' : IsFlowLine F O x') {ι : Fin n → ℝ} (hι : ∀ i, 0 < ι i) {lam : Fin n → ℝ → ℝ}
    (hmn : D.m ≤ n) {ε : ℝ} (hε : 0 < ε) (hBd1 : 1 ≤ D.Bd) (hBd : 3 * n ≤ ε / 2 * D.Bd) {s : ℝ} (hs : 0 < s)
    (hd : ∀ i, ∃ d : ℝ, |d| ≤ 3 ∧ HasDerivWithinAt (lam i) d (Ici s) s)
    (hpair : PairEst D ε (logTime x' s - logTime x s)
      (ycurve F D ι lam x' s - ycurve F D ι lam x s) (wcurve F D ι lam x' s - wcurve F D ι lam x s)) :
    PairDyn D.blk D.A D.m ε (fun s => ycurve F D ι lam x' s - ycurve F D ι lam x s) s := by
  classical
  choose d hd3 hd using hd
  obtain ⟨ab, hab0, habB, hblock⟩ := hpair.block
  set Δy := ycurve F D ι lam x' s - ycurve F D ι lam x s with hΔy
  set Δw := wcurve F D ι lam x' s - wcurve F D ι lam x s with hΔw
  let σ : Point n := toLp 2 fun a => slopeSum d (D.blk a) * Δy a
  have hab1 : ∀ i ≤ D.m, 1 ≤ ab i := fun i hi => by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, hab0]
    · exact hBd1.trans (habB i h0 hi)
  refine ⟨Δw - σ, ?_, ab, hab0, hab1, fun i hi => ?_⟩
  · refine ((ycurve_deriv (D := D) hF hx' hι hs hd).sub (ycurve_deriv (D := D) hF hx hι hs hd)).congr_deriv ?_
    ext a
    simp only [hΔw, hΔy, σ, PiLp.sub_apply]
    ring
  · have h1 : blockPart D.blk i (Δw - σ - ab i • diagMul D.A Δy) =
        blockPart D.blk i (Δw - ab i • diagMul D.A Δy) - blockPart D.blk i σ := by
      rw [blockPart_eq, blockPart_eq, blockPart_eq, ← map_sub]
      congr 1; abel
    have h2 : blockPart D.blk i σ = slopeSum d i • blockPart D.blk i Δy := by
      ext a
      simp only [blockPart_apply, PiLp.smul_apply, smul_eq_mul, σ]
      split_ifs with h
      · rw [h]
      · simp
    show ‖blockPart D.blk i (Δw - σ - ab i • diagMul D.A Δy)‖ ≤ ε * ab i * ‖Δy‖
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    have h3 := hblock i hi
    have h4 : ‖blockPart D.blk i σ‖ ≤ ε / 2 * ab i * ‖Δy‖ := by
      rw [h2, norm_smul, Real.norm_eq_abs]
      have h5 : ‖blockPart D.blk i Δy‖ ≤ ‖Δy‖ := by rw [blockPart_eq]; exact norm_coordProj_le _ _
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0]
        have : slopeSum d 0 = 0 := by simp [slopeSum]
        rw [this, hab0, abs_zero, zero_mul]; positivity
      · have h6 : |slopeSum d i| ≤ 3 * n := (abs_slopeSum_le hd3 i).trans (by
          have : (i:ℝ) ≤ n := by exact_mod_cast hi.trans hmn
          linarith)
        have h7 : 3 * (n:ℝ) ≤ ε / 2 * ab i := hBd.trans (by
          have := habB i h0 hi; gcongr)
        exact mul_le_mul (h6.trans h7) h5 (norm_nonneg _) (by have := hab1 i hi; positivity)
    calc ‖blockPart D.blk i (Δw - ab i • diagMul D.A Δy)‖ + ‖blockPart D.blk i σ‖
        ≤ ε / 2 * ab i * ‖Δy‖ + ε / 2 * ab i * ‖Δy‖ := add_le_add h3 h4
      _ = ε * ab i * ‖Δy‖ := by ring

end LinearFlow
