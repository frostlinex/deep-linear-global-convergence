module

public import LinearFlow.Flow.Decay

/-!
# Convergence of bounded solutions

Łojasiewicz's theorem: a bounded solution of the gradient flow converges if the gradient
inequality holds at every critical point.
-/

@[expose] public section


open Set Filter Topology
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {n : ℕ} {F : Point n → ℝ}

/-- The gradient inequality is trivial at a point that is not critical. -/
theorem lojasiewiczAt_of_ne (hF : AnalyticOnNhd ℝ F univ) {y : Point n} (hy : gradient F y ≠ 0) :
    LojasiewiczAt F y := by
  have hpos : 0 < ‖gradient F y‖ := norm_pos_iff.2 hy
  have h1 : ∀ᶠ z in 𝓝 y, ‖gradient F y‖ / 2 < ‖gradient F z‖ :=
    (analytic_gradient hF y (mem_univ y)).continuousAt.norm.eventually_const_lt (by linarith)
  have h2 : ∀ᶠ z in 𝓝 y, |F z - F y| < 1 := by
    have h3 : Tendsto (fun z => |F z - F y|) (𝓝 y) (𝓝 0) := by
      simpa using ((hF y (mem_univ y)).continuousAt.tendsto.sub_const (F y)).abs
    exact h3.eventually_lt_const one_pos
  refine ⟨‖gradient F y‖ / 2, by linarith, 3 / 4, by constructor <;> norm_num, ?_⟩
  filter_upwards [h1, h2] with z h3 h4
  have h5 : |F z - F y| ^ (3 / 4 : ℝ) ≤ 1 := Real.rpow_le_one (abs_nonneg _) h4.le (by norm_num)
  nlinarith

/-- **Convergence of bounded solutions.** -/
theorem converges_of_bounded (hF : AnalyticOnNhd ℝ F univ)
    (hloj : ∀ y, gradient F y = 0 → LojasiewiczAt F y) {x : ℝ → Point n} (hx : IsFlowLine F univ x)
    {ρ : ℝ} (hb : ∀ t, 0 ≤ t → ‖x t‖ ≤ ρ) : ∃ xs, Tendsto x atTop (𝓝 xs) := by
  -- an accumulation point
  obtain ⟨y, -, hy⟩ : ∃ y ∈ Metric.closedBall (0 : Point n) ρ, MapClusterPt y atTop x :=
    (isCompact_closedBall (0 : Point n) ρ).exists_mapClusterPt_of_frequently
      ((eventually_ge_atTop (0:ℝ)).mono fun t ht => mem_closedBall_zero_iff.2 (hb t ht)).frequently
  have hyF : MapClusterPt (F y) atTop fun t => F (x t) :=
    hy.continuousAt_comp (hF y (mem_univ y)).continuousAt
  obtain ⟨c, hc, θ, ⟨hθ1, hθ2⟩, hineq⟩ : LojasiewiczAt F y := by
    by_cases h : gradient F y = 0
    · exact hloj y h
    · exact lojasiewiczAt_of_ne hF h
  let e : ℝ → ℝ := fun t => F (x t) - F y
  have hed : ∀ t > 0, HasDerivAt e (-‖gradient F (x t)‖ ^ 2) t := fun t ht =>
    (energy_deriv hF hx ht).sub_const _
  have hanti : AntitoneOn e (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => (hed t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hed t (by simpa using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [(hed t (by simpa using ht)).deriv]
    simp
  have hfreq : ∀ δ > 0, ∃ᶠ t in atTop, |e t| < δ := fun δ hδ => by
    have := hyF.frequently (Metric.ball_mem_nhds (F y) hδ)
    exact this.mono fun t ht => by simpa [e, Real.dist_eq] using ht
  have he0 : ∀ t > 0, 0 ≤ e t := by
    intro t ht
    by_contra h
    push Not at h
    obtain ⟨s, hs1, hs2⟩ := ((hfreq (-e t) (by linarith)).and_eventually
      (eventually_ge_atTop t)).exists
    have h1 := hanti ht (ht.trans_le hs2) hs2
    rw [abs_lt] at hs1
    linarith
  have helim : Tendsto e atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨s, hs1, hs2⟩ := ((hfreq δ hδ).and_eventually (eventually_gt_atTop 0)).exists
    refine ⟨s, fun t ht => ?_⟩
    have h1 := hanti hs2 (hs2.trans_le ht) ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (he0 t (hs2.trans_le ht))]
    exact h1.trans_lt ((le_abs_self _).trans_lt hs1)
  by_cases hstop : ∃ t₁ > 0, e t₁ = 0
  · -- the solution is eventually stationary
    obtain ⟨t₁, ht₁, h1⟩ := hstop
    have h2 : ∀ t ≥ t₁, e t = 0 := fun t ht =>
      le_antisymm (h1 ▸ hanti ht₁ (ht₁.trans_le ht) ht) (he0 t (ht₁.trans_le ht))
    have h3 : ∀ t > t₁, gradient F (x t) = 0 := by
      intro t ht
      have h4 : e =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds ht] with r hr using h2 r (le_of_lt hr)
      have h5 := (hed t (ht₁.trans ht)).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h4)
      have h6 : ‖gradient F (x t)‖ ^ 2 = 0 := by linarith
      simpa using h6
    refine ⟨x (t₁ + 1), tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (t₁ + 1)] with t ht
    have h6 : ∀ u ∈ Ioi t₁, HasDerivAt x 0 u := fun u hu => by
      have := hx.hasDerivAt (ht₁.trans hu)
      rwa [h3 u hu, neg_zero] at this
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun u hu => (h6 u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (h6 u hu).deriv) (mem_Ioi.2 (lt_add_one t₁)) (mem_Ioi.2 (by linarith))
  push Not at hstop
  have hepos : ∀ t > 0, 0 < e t := fun t ht => lt_of_le_of_ne (he0 t ht) (Ne.symm (hstop t ht))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hineq
  have hcθ : 0 < c * (1 - θ) := mul_pos hc (by linarith)
  let H : ℝ → ℝ := fun t => (c * (1 - θ))⁻¹ * e t ^ (1 - θ)
  have hHlim : Tendsto H atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => e t ^ (1 - θ)) atTop (𝓝 (0 ^ (1 - θ))) :=
      helim.rpow_const (Or.inr (by linarith))
    rw [Real.zero_rpow (by linarith)] at h1
    have h2 := h1.const_mul (c * (1 - θ))⁻¹
    rwa [mul_zero] at h2
  have hH0 : ∀ t > 0, 0 ≤ H t := fun t ht =>
    mul_nonneg (inv_nonneg.2 hcθ.le) (Real.rpow_nonneg (he0 t ht) _)
  have hφd : ∀ t > 0, HasDerivAt (fun t => e t ^ (1 - θ))
      (-‖gradient F (x t)‖ ^ 2 * (1 - θ) * e t ^ ((1 - θ) - 1)) t := fun t ht =>
    (hed t ht).rpow_const (Or.inl (hepos t ht).ne')
  -- the length of the solution as long as it stays in the ball
  have hlen : ∀ t₀ > 0, ∀ t₁ ≥ t₀, (∀ u ∈ Ico t₀ t₁, x u ∈ Metric.ball y r) →
      ‖x t₁ - x t₀‖ ≤ H t₀ - H t₁ := by
    intro t₀ ht₀ t₁ ht₁ hin
    have h0 : ‖x t₁ - x t₀‖ ≤ (c * (1 - θ))⁻¹ * (e t₀ ^ (1 - θ) - e t₁ ^ (1 - θ)) := by
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := t₀) (b := t₁)
        (f := fun u => x u - x t₀) (f' := fun u => -gradient F (x u))
        (B := fun u => (c * (1 - θ))⁻¹ * (e t₀ ^ (1 - θ) - e u ^ (1 - θ)))
        (B' := fun u => (c * (1 - θ))⁻¹ * (‖gradient F (x u)‖ ^ 2 * (1 - θ) * e u ^ ((1 - θ) - 1)))
        (fun u hu => ((hx.hasDerivAt (ht₀.trans_le hu.1)).sub_const _).continuousAt.continuousWithinAt)
        (fun u hu => ((hx.hasDerivAt (ht₀.trans_le hu.1)).sub_const _).hasDerivWithinAt)
        (by simp) (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_) (Set.right_mem_Icc.2 ht₁)
      · exact ContinuousAt.continuousWithinAt (continuousAt_const.mul
          (continuousAt_const.sub (hφd u (ht₀.trans_le hu.1)).continuousAt))
      · have h2 : HasDerivAt (fun u => (c * (1 - θ))⁻¹ * (e t₀ ^ (1 - θ) - e u ^ (1 - θ)))
            ((c * (1 - θ))⁻¹ * (‖gradient F (x u)‖ ^ 2 * (1 - θ) * e u ^ ((1 - θ) - 1))) u := by
          have h3 := ((hφd u (ht₀.trans_le hu.1)).const_sub (e t₀ ^ (1 - θ))).const_mul (c * (1 - θ))⁻¹
          refine h3.congr_deriv ?_
          ring
        exact h2.hasDerivWithinAt
      · have hu0 : 0 < u := ht₀.trans_le hu.1
        have h2 := hball (x u) (hin u hu)
        rw [show F (x u) - F y = e u from rfl, abs_of_nonneg (he0 u hu0)] at h2
        have h3 := hepos u hu0
        have h4 : (1 - θ) - 1 = -θ := by ring
        have h5 : 0 < e u ^ θ := Real.rpow_pos_of_pos h3 _
        rw [norm_neg, h4, Real.rpow_neg h3.le]
        have h6 : (c * (1 - θ))⁻¹ * (‖gradient F (x u)‖ ^ 2 * (1 - θ) * (e u ^ θ)⁻¹) =
            ‖gradient F (x u)‖ * (‖gradient F (x u)‖ / (c * e u ^ θ)) := by
          have : 1 - θ ≠ 0 := by linarith
          field_simp
        rw [h6]
        have h7 : 1 ≤ ‖gradient F (x u)‖ / (c * e u ^ θ) := (one_le_div (mul_pos hc h5)).2 h2
        nlinarith [norm_nonneg (gradient F (x u))]
    refine h0.trans (le_of_eq ?_)
    simp only [H]; ring
  -- trapping
  refine ⟨y, Metric.tendsto_atTop.2 fun δ hδ => ?_⟩
  let η := min δ r
  have hη : 0 < η := lt_min hδ hr
  obtain ⟨t₀, ⟨h1, h2⟩, ht₀⟩ := (((hy.frequently (Metric.ball_mem_nhds y (half_pos hη))).and_eventually
    (hHlim.eventually_lt_const (half_pos hη))).and_eventually (eventually_gt_atTop 0)).exists
  have htrap : ∀ t ≥ t₀, x t ∈ Metric.ball y η := by
    by_contra hcon
    push Not at hcon
    let A : Set ℝ := {t | t₀ ≤ t ∧ η ≤ dist (x t) y}
    have hA : A.Nonempty := by
      obtain ⟨t, ht, h3⟩ := hcon
      exact ⟨t, ht, not_lt.1 h3⟩
    have hAc : IsClosed A := by
      have h3 : ContinuousOn (fun t => dist (x t) y) (Ici t₀) := by
        intro t ht
        have h4 : ContinuousAt (fun t => dist (x t) y) t :=
          (hx.hasDerivAt (ht₀.trans_le ht)).continuousAt.dist continuousAt_const
        exact h4.continuousWithinAt
      have : A = Ici t₀ ∩ (fun t => dist (x t) y) ⁻¹' Ici η := by ext t; rfl
      rw [this]
      exact h3.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    have hAb : BddBelow A := ⟨t₀, fun t ht => ht.1⟩
    have hmem := hAc.csInf_mem hA hAb
    have hin : ∀ u ∈ Ico t₀ (sInf A), x u ∈ Metric.ball y r := by
      intro u hu
      have h3 : u ∉ A := fun h => absurd (csInf_le hAb h) (not_le.2 hu.2)
      have h4 : dist (x u) y < η := by
        by_contra h5
        exact h3 ⟨hu.1, not_lt.1 h5⟩
      exact h4.trans_le (min_le_right _ _)
    have h3 := hlen t₀ ht₀ (sInf A) hmem.1 hin
    have h4 := hH0 (sInf A) (ht₀.trans_le hmem.1)
    have h5 : dist (x (sInf A)) y ≤ ‖x (sInf A) - x t₀‖ + dist (x t₀) y := by
      rw [← dist_eq_norm]; exact dist_triangle _ _ _
    have h6 : dist (x t₀) y < η / 2 := h1
    linarith [hmem.2]
  exact ⟨t₀, fun t ht => (htrap t ht).trans_le (min_le_left _ _)⟩

end LinearFlow
