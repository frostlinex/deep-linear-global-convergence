module

public import LinearFlow.Pairs.Dynamics
public import LinearFlow.Pairs.Horizon
public import LinearFlow.Flow.Backward
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The classes of Section 5.1

`ClassData` records the parameters of one class, `ClassData.Valid` the relations between
them (items (3)-(9)), and `ClassData.Mem` the conditions on a solution from the entry time
on (items (2), (8), (10)).
-/

@[expose] public section


open Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace NNReal

noncomputable section
namespace LinearFlow

variable {n ℓ : ℕ}

/-- The parameters of one class. `s₀` is the entry time in logarithmic time. -/
structure ClassData (n ℓ : ℕ) where
  /-- pattern, frame `U`, diagonal entries `A`, tolerance `η`, lower bound `B` for the scales -/
  D : FrameData n
  /-- the ball -/
  B : Set (Point n)
  /-- endpoint functions, their derivative, and the constant matrix close to it -/
  h : Point n → Point ℓ
  h' : Point n → Point n →L[ℝ] Point ℓ
  Ξ : Point n →L[ℝ] Point ℓ
  /-- the chosen piece of the partition of `𝒢` and the chosen box -/
  Q : Env n × Point n → Prop
  box : Fin n → ℚ × ℚ
  /-- the center `ι` of the box in (5.3) and the rational slopes `χ` -/
  ι : Fin n → ℝ
  χ : Fin n → ℝ
  (β γ ρ g ε κ ν δh ϑ ω s₀ : ℝ)

variable (F : Point n → ℝ) (O : Set (Point n)) (c : ClassData n ℓ)

/-- `C_n = √(2(n+1))`. -/
def Cn (n : ℕ) : ℝ := √(2 * ((n : ℝ) + 1))

/-- The relations between the parameters of a class. -/
structure ClassData.Valid : Prop where
  n_pos : 0 < n
  analytic : AnalyticOnNhd ℝ F O
  convex : Convex ℝ c.B
  compact : IsCompact (closure c.B)
  subset : closure c.B ⊆ O
  frame : Orthonormal ℝ c.D.U
  blk_le : ∀ a, c.D.blk a ≤ c.D.m
  m_le : c.D.m ≤ n
  η_nonneg : 0 ≤ c.D.η
  Bd_one : 1 ≤ c.D.Bd
  Bd_large : 3 * n ≤ c.ε / 2 * c.D.Bd
  g_pos : 0 < c.g
  κ_pos : 0 < c.κ
  κ_le : c.κ ≤ 1 / 4
  ε_pos : 0 < c.ε
  ν_pos : 0 < c.ν
  δh_nonneg : 0 ≤ c.δh
  gap : ∀ a, c.D.A a ≠ 0 → c.g ≤ |c.D.A a|
  inv : ∀ a, c.D.blk a ≠ 0 → c.D.A a ≠ 0
  ε_lt : Cn n * c.ε < c.γ
  ε_le : Cn n * c.ε ≤ c.g * c.κ / 3
  δh_le : 16 * Cn n * c.δh ≤ c.ν
  κ_Ξ : 8 * c.κ * ‖c.Ξ‖ ≤ c.ν
  η_Ξ : 16 * Cn n * c.D.η * ‖c.Ξ‖ ≤ c.ν
  sing : ∀ v ∈ kerSub c.D.blk c.D.A, v ∈ (stripSub c.D.blk c.D.A c.D.U c.Ξ)ᗮ →
    c.ν * ‖v‖ ≤ ‖c.Ξ (zeroPart c.D.blk c.D.U v)‖
  γ_pos : 0 < c.γ
  γ_lt : c.γ < c.β
  ω_pos : 0 < c.ω
  ω_le : c.ω ≤ 1
  ϑ_pos : 0 < c.ϑ
  rate : 4 * n * c.ω * Real.log 5 ≤ c.ρ * c.ϑ
  χ_mem : ∀ i, c.χ i ∈ Icc (0:ℝ) 1
  box_good : GoodBox c.box
  ι_pos : ∀ i, 0 < c.ι i
  box_center : ∀ τ : Fin n → ℝ, (∀ i, |τ i| ≤ c.ϑ) → InBox c.box fun i => c.ι i * Real.exp (τ i)
  endpoint : ∀ y ∈ c.B, HasFDerivAt c.h (c.h' y) y ∧ ‖c.h' y - c.Ξ‖ ≤ c.δh
  piece : ∀ e x₀ x₁, c.Q (e, x₀) → c.Q (e, x₁) →
    PairEst c.D c.ε (x₁ - x₀) (yval F c.D e x₁ - yval F c.D e x₀) (wval F c.D e x₁ - wval F c.D e x₀)
  s₀_ge : 1 ≤ c.s₀

/-- The conditions on a solution of the class. -/
structure ClassData.Mem (x : ℝ → Point n) : Prop where
  flow : IsFlowLine F O x
  limit : ∃ xs ∈ c.B, c.h xs = 0 ∧ ∀ s ≥ c.s₀, ‖logTime x s - xs‖ ≤ n * Real.exp (-c.β * s) ∧
    ∀ j, 1 ≤ j → j ≤ n → ‖jet F j (state x s)‖ ≤ n * Real.exp (-c.β * s)
  ball : ∀ s ≥ c.s₀, logTime x s ∈ c.B
  scale_ge : ∀ s ≥ c.s₀, ∀ i, 1 ≤ c.D.scN F (state x s) i
  slope : ∀ i, ∀ s ≥ c.s₀, ∀ s' ≥ c.s₀,
    |(Real.log (c.D.scN F (state x s) i) - c.χ i * s) -
      (Real.log (c.D.scN F (state x s') i) - c.χ i * s')| ≤ c.ω * |s - s'|
  piece : ∀ s ≥ c.s₀, ∀ v, InBox c.box v → c.Q (c.D.env F (state x s) v, logTime x s)

/-- A solution follows the divisor curve built from `λ` on `[s₀, s₀+T]`. -/
def ClassData.Follows (lam : Fin n → ℝ → ℝ) (T : ℝ) (x : ℝ → Point n) : Prop :=
  ∀ i, ∀ s ∈ Icc c.s₀ (c.s₀ + T), |lam i s - Real.log (c.D.scN F (state x s) i)| ≤ c.ϑ

variable {F O c}

/-- Along the horizon a solution that follows `λ` lies in the piece with parameter `(q, μ(s))`,
and the divisors are at least `1`. -/
theorem ClassData.Mem.follow {x : ℝ → Point n} (V : c.Valid F O) (hx : c.Mem F O x)
    {lam : Fin n → ℝ → ℝ} {T : ℝ} (hf : c.Follows F lam T x) {s : ℝ} (hs : s ∈ Icc c.s₀ (c.s₀ + T)) :
    c.Q ((Real.exp s, muCurve c.ι lam s), logTime x s) ∧
      ∀ j, 1 ≤ divs (extD (muCurve c.ι lam s)) j := by
  have h1 := hx.scale_ge s hs.1
  obtain ⟨v, hv, he⟩ := env_eq_muCurve (F := F) (D := c.D) (x := x) (s := s) V.box_center
    (fun i => lt_of_lt_of_le one_pos (h1 i)) (fun i => hf i s hs)
  refine ⟨he ▸ hx.piece s hs.1 v hv, fun j => ?_⟩
  have h2 : ∀ i, 1 ≤ muCurve c.ι lam s i := fun i => by
    have h3 : muCurve c.ι lam s i = v i * c.D.scN F (state x s) i :=
      (congrFun (congrArg Prod.snd he) i).symm
    rw [h3]
    have h4 : (1:ℝ) ≤ v i := by
      have h5 : (1:ℝ) ≤ ((c.box i).1 : ℝ) := by exact_mod_cast (V.box_good i).1
      linarith [(hv i).1]
    exact one_le_mul_of_one_le_of_one_le h4 (h1 i)
  refine Finset.one_le_prod₀ fun i _ => ?_
  unfold extD
  split_ifs
  · exact h2 _
  · exact le_rfl

/-- Lemma 5.1 for two solutions that follow the same curve. -/
theorem ClassData.Mem.pairEst {x x' : ℝ → Point n} (V : c.Valid F O) (hx : c.Mem F O x)
    (hx' : c.Mem F O x') {lam : Fin n → ℝ → ℝ} {T : ℝ} (hf : c.Follows F lam T x)
    (hf' : c.Follows F lam T x') {s : ℝ} (hs : s ∈ Icc c.s₀ (c.s₀ + T)) :
    PairEst c.D c.ε (logTime x' s - logTime x s)
      (ycurve F c.D c.ι lam x' s - ycurve F c.D c.ι lam x s)
      (wcurve F c.D c.ι lam x' s - wcurve F c.D c.ι lam x s) :=
  V.piece _ _ _ (hx.follow V hf hs).1 (hx'.follow V hf' hs).1

/-! ### Bounds for the blocks of `y` and `w` -/

/-- Block `i` of the coordinates of a vector in an orthonormal frame, divided by `α ≥ 1`. -/
theorem norm_block_frame_le {U : Fin n → Point n} (hU : Orthonormal ℝ U) (blk : Fin n → ℕ) (i : ℕ)
    (v : Fin n → Point n) (α : Fin n → ℝ) (z : Point n) (hv : ∀ a, blk a = i → v a = z)
    (hα : ∀ a, blk a = i → 1 ≤ α a) :
    ‖blockPart blk i (toLp 2 fun a => ⟪U a, v a⟫ / α a)‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, frame_norm_sq hU z]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [blockPart_apply]
  split_ifs with h
  · show ‖⟪U a, v a⟫ / α a‖ ^ 2 ≤ _
    rw [hv a h, norm_div, div_pow, Real.norm_eq_abs, sq_abs]
    refine div_le_self (sq_nonneg _) ?_
    have := hα a h
    rw [Real.norm_of_nonneg (by linarith)]
    nlinarith
  · simp [sq_nonneg]

theorem ClassData.Mem.norm_y_block {x : ℝ → Point n} (V : c.Valid F O) (hx : c.Mem F O x)
    {lam : Fin n → ℝ → ℝ} {T : ℝ} (hf : c.Follows F lam T x) {s : ℝ} (hs : s ∈ Icc c.s₀ (c.s₀ + T))
    (i : ℕ) : ‖blockPart c.D.blk i (ycurve F c.D c.ι lam x s)‖ ≤ ‖jet F i (state x s)‖ :=
  norm_block_frame_le V.frame c.D.blk i (fun a => jet F (c.D.blk a) (state x s)) _ _
    (fun a ha => by rw [ha]) fun a _ => (hx.follow V hf hs).2 _

theorem ClassData.Mem.norm_w_block {x : ℝ → Point n} (V : c.Valid F O) (hx : c.Mem F O x)
    {lam : Fin n → ℝ → ℝ} {T : ℝ} (hf : c.Follows F lam T x) {s : ℝ} (hs : s ∈ Icc c.s₀ (c.s₀ + T))
    (i : ℕ) : ‖blockPart c.D.blk i (wcurve F c.D c.ι lam x s)‖ ≤ ‖jet F (i + 1) (state x s)‖ :=
  norm_block_frame_le V.frame c.D.blk i (fun a => jet F (c.D.blk a + 1) (state x s)) _ _
    (fun a ha => by rw [ha]) fun a _ => (hx.follow V hf hs).2 _

/-! ### The endpoint equations at the horizon -/

/-- `|Ξ Δx| ≤ C e^{-βs} + δ_h |Δx|`, from `h(x_*) = 0` and the mean value theorem on the ball. -/
theorem ClassData.Mem.endpoint_bound {x x' : ℝ → Point n} (V : c.Valid F O) (hx : c.Mem F O x)
    (hx' : c.Mem F O x') {s : ℝ} (hs : c.s₀ ≤ s) :
    ‖c.Ξ (logTime x' s - logTime x s)‖ ≤
      (2 * n * (‖c.Ξ‖ + c.δh)) * Real.exp (-c.β * s) + c.δh * ‖logTime x' s - logTime x s‖ := by
  have hmv : ∀ y ∈ c.B, ∀ z ∈ c.B, ‖c.h z - c.h y - c.Ξ (z - y)‖ ≤ c.δh * ‖z - y‖ := fun y hy z hz =>
    V.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun w hw => (V.endpoint w hw).1.hasFDerivWithinAt) (fun w hw => (V.endpoint w hw).2) hy hz
  have hsmall : ∀ y : ℝ → Point n, c.Mem F O y →
      ‖c.h (logTime y s)‖ ≤ (‖c.Ξ‖ + c.δh) * (n * Real.exp (-c.β * s)) := by
    intro y hy
    obtain ⟨ys, hysB, hys0, hys⟩ := hy.limit
    have h1 := hmv ys hysB _ (hy.ball s hs)
    rw [hys0, sub_zero] at h1
    have h2 := (hys s hs).1
    have h3 : ‖c.h (logTime y s)‖ ≤ ‖c.h (logTime y s) - c.Ξ (logTime y s - ys)‖ +
        ‖c.Ξ (logTime y s - ys)‖ := by
      have := norm_add_le (c.h (logTime y s) - c.Ξ (logTime y s - ys)) (c.Ξ (logTime y s - ys))
      rwa [sub_add_cancel] at this
    have h4 := c.Ξ.le_opNorm (logTime y s - ys)
    calc ‖c.h (logTime y s)‖ ≤ (‖c.Ξ‖ + c.δh) * ‖logTime y s - ys‖ := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (add_nonneg (norm_nonneg _) V.δh_nonneg)
  have h1 := hmv _ (hx.ball s hs) _ (hx'.ball s hs)
  have h2 := hsmall x hx
  have h3 := hsmall x' hx'
  have h4 : c.Ξ (logTime x' s - logTime x s) = (c.h (logTime x' s) - c.h (logTime x s)) -
      (c.h (logTime x' s) - c.h (logTime x s) - c.Ξ (logTime x' s - logTime x s)) := by abel
  rw [h4]
  have h5 := norm_sub_le (c.h (logTime x' s) - c.h (logTime x s))
    (c.h (logTime x' s) - c.h (logTime x s) - c.Ξ (logTime x' s - logTime x s))
  have h6 := norm_sub_le (c.h (logTime x' s)) (c.h (logTime x s))
  linarith

/-! ### Two members whose states meet -/

theorem ClassData.Mem.eq_of_meet {x x' : ℝ → Point n} (V : c.Valid F O) (hx : c.Mem F O x)
    (hx' : c.Mem F O x') {s : ℝ} (hs : c.s₀ ≤ s) (h : logTime x s = logTime x' s) :
    logTime x c.s₀ = logTime x' c.s₀ := by
  obtain ⟨L, hL⟩ := exists_lipschitz_gradient V.analytic V.compact V.subset
  have h0 : 0 ≤ Real.exp c.s₀ - 1 := by linarith [Real.add_one_le_exp c.s₀, V.s₀_ge]
  have hmem : ∀ y : ℝ → Point n, c.Mem F O y →
      ∀ t ∈ Icc (Real.exp c.s₀ - 1) (Real.exp s - 1), y t ∈ closure c.B := by
    intro y hy t ht
    have h1 : 0 < 1 + t := by linarith [Real.exp_pos c.s₀, ht.1]
    have h2 : c.s₀ ≤ Real.log (1 + t) := by
      rw [Real.le_log_iff_exp_le h1]; linarith [ht.1]
    have h3 := hy.ball _ h2
    have h4 : logTime y (Real.log (1 + t)) = y t := by
      simp [logTime, Real.exp_log h1]
    rw [h4] at h3
    exact subset_closure h3
  exact LinearFlow.eq_of_meet hL hx.flow hx'.flow h0 (by linarith [Real.exp_le_exp.2 hs])
    (hmem x hx) (hmem x' hx') h

end LinearFlow
