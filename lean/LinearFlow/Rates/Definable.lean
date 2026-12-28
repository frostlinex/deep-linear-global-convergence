module

public import LinearFlow.Assembly.Package
public import LinearFlow.Geometry.Thin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Łojasiewicz gradient inequality in polynomially bounded structures

Let `F` be analytic and definable in a polynomially bounded o-minimal structure. Choose for each small
`u > 0` a point `x(u)` near `y` with `|F(x(u)) - F(y)| = u` at which `|∇F|` is as small as possible. With
`u = e^{-s}` this is a germ of a definable curve, so it converges, and its velocity tends to zero. In a
polynomially bounded structure the velocity is `O(e^{-α s})` for some `α > 0`. Differentiating
`F(x(u)) = F(y) ± u` gives `|∇F(x(u))| ≥ c u^{1-α}`.
-/

@[expose] public section


open Set WithLp Filter Topology
open DefinableGradient DefinableGradient.OMinimal
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {S : OMinimal} {n : ℕ}

/-- An o-minimal structure is polynomially bounded if every definable function of one variable is
bounded by a power for large arguments. -/
def PolyBounded (S : OMinimal) : Prop :=
  ∀ f : ℝ → ℝ, Dfn S f → ∃ k : ℕ, ∀ᶠ t in atTop, |f t| ≤ t ^ k

/-- A constant curve. Its observations are the definable functions of `e^s`. -/
def triv : ℝ → Point 1 := fun _ => 0

theorem tame_triv (S : OMinimal) : Tame S triv := by
  have h1 : IsFlowLine (fun _ : Point 1 => (0:ℝ)) univ triv := by
    refine ⟨fun _ _ => mem_univ _, fun t _ => ?_⟩
    have : gradient (fun _ : Point 1 => (0:ℝ)) (triv t) = 0 := by
      simp
    rw [this, neg_zero]
    exact hasDerivWithinAt_const t (Ici 0) (0 : Point 1)
  refine tame_of_tendsto one_pos (fun _ _ => analyticAt_const) isOpen_univ (fun y r _ => ?_) h1 (mem_univ 0)
    tendsto_const_nhds
  have h2 : DefP S fun x : Point 1 => ‖x - y‖ < r :=
    DefP.lt (Dfn.norm (Dfn.vsub Dfn.id (Dfn.const y))) (Dfn.const r)
  have h3 : DefP S fun x : Point 1 => x ∈ Metric.ball y r :=
    h2.congr fun x => by rw [Metric.mem_ball, dist_eq_norm]
  exact Dfn.defScalar (Dfn.const (0:ℝ)) h3

/-- The definable function of `e^s` behind an observation of the constant curve. -/
theorem Obs.exists_fun {φ : ℝ → ℝ} (h : Obs S triv φ) :
    ∃ g : ℝ → ℝ, Dfn S g ∧ ∀ᶠ s in atTop, φ s = g (Real.exp s) := by
  obtain ⟨Υ, hΥ, h1⟩ := h
  exact ⟨fun t => Υ (0, t), hΥ.comp (Dfn.prodMk (Dfn.const 0) Dfn.id), h1⟩

/-- In a polynomially bounded structure an observation that tends to zero decays exponentially in
`s`. -/
theorem obs_exp_decay (hS : PolyBounded S) {φ : ℝ → ℝ} (h : Obs S triv φ) (h0 : Tendsto φ atTop (𝓝 0)) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ s in atTop, |φ s| ^ m ≤ 2 * Real.exp (-s) := by
  obtain ⟨g, hg, hφ⟩ := h.exists_fun
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun s => g (Real.exp s)) atTop (𝓝 0) := h0.congr' hφ
    have h2 := h1.comp Real.tendsto_log_atTop
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp, Real.exp_log ht]
  -- a definable function that almost gives the last time `t` with `|g t| ≥ 1/v`
  obtain ⟨T, hT, hTsel⟩ := exists_dfn_choice (S := S)
    (P := fun v t : ℝ => 1 ≤ v * |g t| ∧ ∀ t', 1 ≤ v * |g t'| → t' ≤ t + 1) (by
      refine DefP.and (DefP.le (by fun_prop) (by fun_prop)) (DefP.forall ?_)
      exact DefP.imp (DefP.le (by fun_prop) (by fun_prop)) (DefP.le (by fun_prop) (by fun_prop)))
  obtain ⟨k, hk⟩ := hS T hT
  refine ⟨k + 1, Nat.succ_pos k, ?_⟩
  have hkey : ∀ᶠ t in atTop, |g t| ^ (k + 1) ≤ 2 / t := by
    obtain ⟨v₀, hv₀⟩ := eventually_atTop.1 hk
    have h1 : ∀ᶠ t in atTop, |g t| < 1 / (max v₀ 1) := by
      have := (hg0.abs).eventually_lt_const (show |(0:ℝ)| < 1 / max v₀ 1 by
        rw [abs_zero]; positivity)
      exact this
    filter_upwards [h1, eventually_ge_atTop 2] with t h2 h3
    rcases (abs_nonneg (g t)).eq_or_lt with h4 | h4
    · rw [← h4, zero_pow (Nat.succ_ne_zero k)]; positivity
    set v := 1 / |g t| with hv
    have h5 : max v₀ 1 ≤ v := by
      rw [hv, le_div_iff₀ h4]
      rw [lt_div_iff₀ (by positivity)] at h2
      linarith
    have h6 : 1 ≤ v * |g t| := by rw [hv, div_mul_cancel₀ _ h4.ne']
    -- the set of such times is bounded
    have hv0 : 0 < v := lt_of_lt_of_le one_pos ((le_max_right _ _).trans h5)
    obtain ⟨B, hB⟩ : ∃ B, ∀ t', 1 ≤ v * |g t'| → t' ≤ B := by
      have := (hg0.abs).eventually_lt_const (show |(0:ℝ)| < 1 / v by rw [abs_zero]; positivity)
      obtain ⟨B, hB⟩ := eventually_atTop.1 this
      refine ⟨B, fun t' ht' => ?_⟩
      by_contra hlt
      have h7 := hB t' (not_le.1 hlt).le
      rw [lt_div_iff₀ hv0] at h7
      linarith [mul_comm v |g t'|]
    obtain ⟨t₁, ht₁, ht₂⟩ : ∃ t₁, 1 ≤ v * |g t₁| ∧ ∀ t', 1 ≤ v * |g t'| → t' ≤ t₁ + 1 := by
      have hne : {t' | 1 ≤ v * |g t'|}.Nonempty := ⟨t, h6⟩
      have hbdd : BddAbove {t' | 1 ≤ v * |g t'|} := ⟨B, fun t' h => hB t' h⟩
      obtain ⟨t₁, h8, h9⟩ := exists_lt_of_lt_csSup hne (show sSup {t' | 1 ≤ v * |g t'|} - 1 <
        sSup {t' | 1 ≤ v * |g t'|} by linarith)
      exact ⟨t₁, h8, fun t' h => by linarith [le_csSup hbdd h]⟩
    have h7 := (hTsel v ⟨t₁, ht₁, ht₂⟩).2 t h6
    have h8 := (le_abs_self _).trans (hv₀ v ((le_max_left _ _).trans h5))
    have h9 : (1:ℝ) ≤ v ^ k := one_le_pow₀ ((le_max_right _ _).trans h5)
    have h10 : t ≤ 2 * v ^ k := by linarith
    -- so `t |g t|^k ≤ 2`
    have h11 : |g t| < 1 := h2.trans_le (by
      rw [div_le_one (by positivity)]; exact le_max_right _ _)
    have h12 : v ^ k * |g t| ^ k = 1 := by rw [← mul_pow, hv, div_mul_cancel₀ _ h4.ne', one_pow]
    rw [le_div_iff₀ (by linarith)]
    have h13 : |g t| ^ k * t ≤ 2 := by
      calc |g t| ^ k * t ≤ |g t| ^ k * (2 * v ^ k) := mul_le_mul_of_nonneg_left h10 (by positivity)
        _ = 2 := by linear_combination 2 * h12
    have h14 : 0 ≤ |g t| ^ k * t := by positivity
    calc |g t| ^ (k + 1) * t = |g t| * (|g t| ^ k * t) := by ring
      _ ≤ 1 * (|g t| ^ k * t) := mul_le_mul_of_nonneg_right h11.le h14
      _ ≤ 2 := by linarith
  filter_upwards [hφ, Real.tendsto_exp_atTop.eventually hkey] with s h1 h2
  rw [h1, Real.exp_neg, ← div_eq_mul_inv]; exact h2

/-- The same with an exponent `α ∈ (0, 1/2)`. -/
theorem obs_exp_decay' (hS : PolyBounded S) {φ : ℝ → ℝ} (h : Obs S triv φ) (h0 : Tendsto φ atTop (𝓝 0)) :
    ∃ m : ℕ, ∀ᶠ s in atTop, |φ s| ≤ 2 * Real.exp (-(((m:ℝ) + 3)⁻¹ * s)) := by
  obtain ⟨m, hm, hφ⟩ := obs_exp_decay hS h h0
  refine ⟨m, ?_⟩
  have h1 : ∀ᶠ s in atTop, |φ s| < 1 := (h0.abs).eventually_lt_const (by simp)
  filter_upwards [hφ, h1, eventually_ge_atTop 0] with s h2 h3 h4
  have h5 : |φ s| ^ (m + 3) ≤ 2 * Real.exp (-s) := by
    calc |φ s| ^ (m + 3) ≤ |φ s| ^ m := pow_le_pow_of_le_one (abs_nonneg _) h3.le (by omega)
      _ ≤ _ := h2
  have h6 : (2 * Real.exp (-(((m:ℝ) + 3)⁻¹ * s))) ^ (m + 3) = 2 ^ (m + 3) * Real.exp (-s) := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    field_simp
  have h7 : |φ s| ^ (m + 3) ≤ (2 * Real.exp (-(((m:ℝ) + 3)⁻¹ * s))) ^ (m + 3) := by
    rw [h6]
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    calc (2:ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (m + 3) := pow_le_pow_right₀ one_le_two (by omega)
  exact le_of_pow_le_pow_left₀ (by omega) (by positivity) h7

/-- **The Łojasiewicz gradient inequality** for analytic functions that are definable in a polynomially
bounded o-minimal structure. -/
theorem lojasiewicz_of_polyBounded (hS : PolyBounded S) {O : Set (Point n)} (hO : IsOpen O)
    {F : Point n → ℝ} (hF : AnalyticOnNhd ℝ F O) (hdef : DefinableOnBalls S F O) {y : Point n} (hy : y ∈ O) :
    LojasiewiczAt F y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, 3 / 4, by constructor <;> norm_num, Eventually.of_forall fun x => ?_⟩
    rw [Subsingleton.elim x y, sub_self, abs_zero, Real.zero_rpow (by norm_num), mul_zero]
    exact norm_nonneg _
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hy)
  set B := Metric.ball y r with hB
  have hBO : B ⊆ O := Metric.ball_subset_closedBall.trans hrO
  have hFB : S.DefScalar B F := hdef y r hrO
  have hsm : ContDiffOn ℝ 1 F B := fun x hx => (hF x (hBO hx)).contDiffAt.contDiffWithinAt
  -- total definable functions that agree with `F` and `∇F` on the ball
  let f : Point n → ℝ := B.indicator F
  let G : Point n → Point n := B.indicator (gradient F)
  have hf : Dfn S f := dfn_indicator_scalar hFB
  have hG : Dfn S G := dfn_indicator (gradient_def S (n := ⟨n, hn⟩) Metric.isOpen_ball hsm hFB)
  let K : Set (Point n) := Metric.closedBall y (r / 2)
  have hKB : K ⊆ B := Metric.closedBall_subset_ball (by linarith)
  have hfK : ∀ x ∈ K, f x = F x := fun x hx => indicator_of_mem (hKB hx) F
  have hGK : ∀ x ∈ K, G x = gradient F x := fun x hx => indicator_of_mem (hKB hx) _
  have hKc : IsCompact K := isCompact_closedBall _ _
  let P : ℝ → Point n → Prop := fun t x => (‖x - y‖ ≤ r / 2 ∧ |f x - F y| * t = 1) ∧
    ∀ x', ‖x' - y‖ ≤ r / 2 ∧ |f x' - F y| * t = 1 → ‖G x‖ ≤ ‖G x'‖
  have hP : DefP S fun p : ℝ × Point n => P p.1 p.2 := by
    refine DefP.and (DefP.and (DefP.le (by fun_prop) (by fun_prop)) (DefP.eq (by fun_prop) (by fun_prop)))
      (DefP.forall ?_)
    exact DefP.imp (DefP.and (DefP.le (by fun_prop) (by fun_prop)) (DefP.eq (by fun_prop) (by fun_prop)))
      (DefP.le (by fun_prop) (by fun_prop))
  obtain ⟨X, hX, hXsel⟩ := exists_dfn_choice hP
  have hmemK : ∀ x, x ∈ K ↔ ‖x - y‖ ≤ r / 2 := fun x => by rw [Metric.mem_closedBall, dist_eq_norm]
  -- a minimum of `|∇F|` on the level set exists
  have hmin : ∀ t, (∃ x ∈ K, |F x - F y| * t = 1) → P t (X t) := by
    rintro t ⟨x₀, hx₀, h0⟩
    refine hXsel t ?_
    have hc : IsCompact {x | x ∈ K ∧ |F x - F y| * t = 1} := by
      have h1 : ContinuousOn (fun x => |F x - F y| * t) K := fun x hx =>
        ((((hF x (hBO (hKB hx))).continuousAt).sub continuousAt_const).abs.mul continuousAt_const).continuousWithinAt
      exact hKc.of_isClosed_subset (h1.preimage_isClosed_of_isClosed hKc.isClosed (isClosed_singleton (x := (1:ℝ))))
        fun x hx => hx.1
    have hgc : ContinuousOn (fun x => ‖gradient F x‖) {x | x ∈ K ∧ |F x - F y| * t = 1} := fun x hx =>
      ((analytic_gradient hF x (hBO (hKB hx.1))).continuousAt.norm).continuousWithinAt
    obtain ⟨x₁, hx₁, hmin⟩ := hc.exists_isMinOn ⟨x₀, hx₀, h0⟩ hgc
    refine ⟨x₁, ⟨(hmemK _).1 hx₁.1, by rw [hfK _ hx₁.1]; exact hx₁.2⟩, fun x' hx' => ?_⟩
    have h2 := (hmemK _).2 hx'.1
    rw [hGK _ hx₁.1, hGK _ h2]
    exact hmin ⟨h2, by rw [← hfK _ h2]; exact hx'.2⟩
  -- the level sets are empty for all large `t`, or nonempty for all large `t`
  have hclock : Obs S triv Real.exp := Obs.clock
  have hdec := hclock.decided (tame_triv S) (P := fun t : ℝ => ∃ x : Point n, ‖x - y‖ ≤ r / 2 ∧ |f x - F y| * t = 1)
    (DefP.exists (DefP.and (DefP.le (by fun_prop) (by fun_prop)) (DefP.eq (by fun_prop) (by fun_prop))))
  have hcontF : Tendsto (fun x => |F x - F y|) (𝓝 y) (𝓝 0) := by
    have h1 : ContinuousAt (fun x => |F x - F y|) y := ((hF y hy).continuousAt.sub continuousAt_const).abs
    simpa [ContinuousAt] using h1
  have hKn : ∀ᶠ x in 𝓝 y, x ∈ K := Metric.closedBall_mem_nhds y (by linarith)
  rcases hdec with hev | hev
  swap
  · -- `F` is constant near `y`
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hev
    refine ⟨1, one_pos, 3 / 4, by constructor <;> norm_num, ?_⟩
    filter_upwards [hKn, hcontF.eventually_lt_const (Real.exp_pos (-s₀))] with x hx hlt
    have h1 : F x = F y := by
      by_contra hne
      have h2 : 0 < |F x - F y| := abs_pos.2 (sub_ne_zero.2 hne)
      have h3 : s₀ ≤ -Real.log |F x - F y| := by
        have := Real.log_lt_log h2 hlt
        rw [Real.log_exp] at this; linarith
      refine hs₀ _ h3 ⟨x, (hmemK x).1 hx, ?_⟩
      rw [hfK x hx, Real.exp_neg, Real.exp_log h2, mul_inv_cancel₀ h2.ne']
    rw [h1, sub_self, abs_zero, Real.zero_rpow (by norm_num), mul_zero]
    exact norm_nonneg _
  -- the curve of minimizers
  let ξ : ℝ → Point n := fun s => X (Real.exp s)
  have hsel : ∀ᶠ s in atTop, ξ s ∈ K ∧ |F (ξ s) - F y| * Real.exp s = 1 ∧
      ∀ x' ∈ K, |F x' - F y| * Real.exp s = 1 → ‖gradient F (ξ s)‖ ≤ ‖gradient F x'‖ := by
    filter_upwards [hev] with s hs
    obtain ⟨x₀, hx₀, h0⟩ := hs
    have hx₀' := (hmemK x₀).2 hx₀
    rw [hfK x₀ hx₀'] at h0
    obtain ⟨⟨h1, h2⟩, h3⟩ := hmin (Real.exp s) ⟨x₀, hx₀', h0⟩
    have h1' := (hmemK _).2 h1
    rw [hfK _ h1'] at h2
    refine ⟨h1', h2, fun x' hx' h4 => ?_⟩
    have h5 := h3 x' ⟨(hmemK x').1 hx', by rw [hfK x' hx']; exact h4⟩
    rwa [hGK _ h1', hGK x' hx'] at h5
  have hcoord : ∀ i, Obs S triv fun s => ξ s i := fun i => hclock.map (hX.coordinate i)
  -- its velocity decays exponentially
  have hvel : ∀ i, ∃ m : ℕ, ∀ᶠ s in atTop, |deriv (fun s => ξ s i) s| ≤ 2 * Real.exp (-(((m:ℝ) + 3)⁻¹ * s)) := by
    intro i
    obtain ⟨c, hc⟩ := (hcoord i).limit_of_bounded (tame_triv S) (C := ‖y‖ + r / 2) (by
      filter_upwards [hsel] with s hs
      have h1 : ‖ξ s‖ ≤ ‖y‖ + r / 2 := by
        have h2 := (hmemK _).1 hs.1
        have h3 := norm_add_le y (ξ s - y)
        rw [add_sub_cancel] at h3; linarith
      exact ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (ξ s) i)).trans h1)
    exact obs_exp_decay' hS ((hcoord i).deriv (tame_triv S)) ((hcoord i).deriv_tendsto_zero (tame_triv S) hc)
  choose m hm using hvel
  let M : ℕ := Finset.univ.sup m
  let α : ℝ := ((M:ℝ) + 3)⁻¹
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 / 3 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by have : (0:ℝ) ≤ M := Nat.cast_nonneg M; linarith)
  let v : ℝ → Point n := fun s => toLp 2 fun i => deriv (fun s => ξ s i) s
  have hv : ∀ᶠ s in atTop, ‖v s‖ ≤ 2 * n * Real.exp (-(α * s)) := by
    filter_upwards [eventually_all.2 hm, eventually_ge_atTop 0] with s h1 h2
    have h3 : ∀ i, |v s i| ≤ 2 * Real.exp (-(α * s)) := fun i => by
      refine (h1 i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two)
      refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) h2
      have : m i ≤ M := Finset.le_sup (Finset.mem_univ i)
      have : (m i : ℝ) ≤ M := by exact_mod_cast this
      linarith
    have h4 : ‖v s‖ ≤ ∑ i, |v s i| := by
      have h5 : v s = ∑ i, v s i • EuclideanSpace.single i (1:ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      calc ‖v s‖ = ‖∑ i, v s i • EuclideanSpace.single i (1:ℝ)‖ := by rw [← h5]
        _ ≤ ∑ i, ‖v s i • EuclideanSpace.single i (1:ℝ)‖ := norm_sum_le _ _
        _ = ∑ i, |v s i| := Finset.sum_congr rfl fun i _ => by simp [norm_smul]
    refine h4.trans ((Finset.sum_le_sum fun i _ => h3 i).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hderiv : ∀ᶠ s in atTop, HasDerivAt ξ (v s) s := by
    filter_upwards [eventually_all.2 fun i => (hcoord i).differentiableAt (tame_triv S)] with s h1
    have h2 : HasDerivAt (fun s i => ξ s i) (fun i => deriv (fun s => ξ s i) s) s :=
      hasDerivAt_pi.2 fun i => (h1 i).hasDerivAt
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).symm :
      (Fin n → ℝ) →L[ℝ] Point n).hasFDerivAt.comp_hasDerivAt s h2
  -- the sign of `F - F y` along the curve is constant
  obtain ⟨ε, hε, hval⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ∀ᶠ s in atTop, F (ξ s) = F y + ε * Real.exp (-s) := by
    have hψ : Obs S triv fun s => f (ξ s) - F y :=
      hclock.map (g := fun t => f (X t) - F y) (Dfn.sub (hf.comp hX) (Dfn.const _))
    have habs : ∀ᶠ s in atTop, |F (ξ s) - F y| = Real.exp (-s) := by
      filter_upwards [hsel] with s hs
      rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_left hs.2.1
    rcases hψ.decided (tame_triv S) (P := fun z : ℝ => 0 < z) (DefP.lt (by fun_prop) (by fun_prop)) with h1 | h1
    · refine ⟨1, abs_one, ?_⟩
      filter_upwards [h1, habs, hsel] with s h2 h3 h4
      rw [hfK _ h4.1] at h2
      rw [abs_of_pos h2] at h3; linarith
    · refine ⟨-1, by simp, ?_⟩
      filter_upwards [h1, habs, hsel] with s h2 h3 h4
      rw [hfK _ h4.1] at h2
      rw [abs_of_nonpos (not_lt.1 h2)] at h3; linarith
  -- so the gradient is not too small along the curve
  have hlow : ∀ᶠ s in atTop, Real.exp (-s) ≤ ‖gradient F (ξ s)‖ * (2 * n * Real.exp (-(α * s))) := by
    obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hval
    filter_upwards [hsel, hv, hderiv, eventually_gt_atTop s₁] with s h1 h2 h3 h4
    have hxO : ξ s ∈ O := hBO (hKB h1.1)
    have e1 : HasDerivAt (fun s => F (ξ s)) ⟪gradient F (ξ s), v s⟫ s := by
      have e2 := ((hF _ hxO).differentiableAt.hasFDerivAt).comp_hasDerivAt s h3
      have e3 : ⟪gradient F (ξ s), v s⟫ = fderiv ℝ F (ξ s) (v s) := InnerProductSpace.toDual_symm_apply
      rw [e3]; exact e2
    have e4 : HasDerivAt (fun s => F (ξ s)) (ε * (Real.exp (-s) * -1)) s := by
      have e5 : HasDerivAt (fun s => F y + ε * Real.exp (-s)) (ε * (Real.exp (-s) * -1)) s :=
        (((hasDerivAt_neg s).exp).const_mul ε).const_add (F y)
      refine e5.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h4] with u hu using hs₁ u (le_of_lt hu)
    have e6 := e1.unique e4
    have e7 : |⟪gradient F (ξ s), v s⟫| = Real.exp (-s) := by
      rw [e6, abs_mul, hε, one_mul, mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-s) = |⟪gradient F (ξ s), v s⟫| := e7.symm
      _ ≤ ‖gradient F (ξ s)‖ * ‖v s‖ := abs_real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  -- conclusion
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hsel.and hlow)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨(2 * n)⁻¹, by positivity, 1 - α, ⟨by linarith, by linarith⟩, ?_⟩
  filter_upwards [hKn, hcontF.eventually_lt_const (Real.exp_pos (-s₀))] with x hx hlt
  rcases (abs_nonneg (F x - F y)).eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow (by linarith), mul_zero]; exact norm_nonneg _
  set u := |F x - F y| with hu
  have h1 : s₀ ≤ -Real.log u := by
    have := Real.log_lt_log h0 hlt
    rw [Real.log_exp] at this; linarith
  obtain ⟨⟨-, -, h2⟩, h3⟩ := hs₀ _ h1
  have h4 := h2 x hx (by rw [Real.exp_neg, Real.exp_log h0]; exact mul_inv_cancel₀ h0.ne')
  rw [neg_neg, Real.exp_log h0] at h3
  have h5 : Real.exp (-(α * -Real.log u)) = u ^ α := by
    rw [Real.rpow_def_of_pos h0]; congr 1; ring
  rw [h5] at h3
  have h6 : u ^ (1 - α) * u ^ α = u := by
    rw [← Real.rpow_add h0]; simp
  have h7 : 0 < u ^ α := Real.rpow_pos_of_pos h0 α
  have h8 : u ^ (1 - α) ≤ ‖gradient F (ξ (-Real.log u))‖ * (2 * n) := by
    refine le_of_mul_le_mul_right ?_ h7
    rw [h6]; linarith
  rw [inv_mul_le_iff₀ (by positivity)]
  calc u ^ (1 - α) ≤ ‖gradient F (ξ (-Real.log u))‖ * (2 * n) := h8
    _ ≤ ‖gradient F x‖ * (2 * n) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := mul_comm _ _

end LinearFlow
