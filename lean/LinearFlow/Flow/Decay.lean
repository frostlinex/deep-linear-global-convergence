module

public import LinearFlow.Flow.Jets
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Proposition 2.2: decay at the limit point

The Łojasiewicz gradient inequality at the limit point is an explicit hypothesis.
-/

@[expose] public section


open Set Filter Topology Asymptotics WithLp Finset
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {n : ℕ} {S : OMinimal} {F : Point n → ℝ} {O : Set (Point n)} {x : ℝ → Point n}
  {xs : Point n}

/-- The Łojasiewicz gradient inequality at `x₀`: `|∇F| ≥ c |F - F(x₀)|^θ` near `x₀` with an
exponent `θ ∈ (1/2, 1)`. -/
def LojasiewiczAt (F : Point n → ℝ) (x₀ : Point n) : Prop :=
  ∃ c > 0, ∃ θ ∈ Ioo (1 / 2 : ℝ) 1, ∀ᶠ y in 𝓝 x₀, c * |F y - F x₀| ^ θ ≤ ‖gradient F y‖

/-- A convergent function whose derivative converges has derivative tending to `0`. -/
theorem limit_deriv_eq_zero {g g' : ℝ → ℝ} {c L : ℝ} (hg : ∀ᶠ t in atTop, HasDerivAt g (g' t) t)
    (hc : Tendsto g atTop (𝓝 c)) (hL : Tendsto g' atTop (𝓝 L)) : L = 0 := by
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hg
  have hmv : ∀ s : ℝ, ∃ ξ, s₀ ≤ s → s ≤ ξ ∧ g' ξ = g (s + 1) - g s := by
    intro s
    by_cases hs : s₀ ≤ s
    · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope g g' (show s < s + 1 by linarith)
        (fun r hr => (hs₀ r (hs.trans hr.1)).continuousAt.continuousWithinAt)
        (fun r hr => hs₀ r (hs.trans hr.1.le))
      exact ⟨ξ, fun _ => ⟨hξ.1.le, by simpa using he⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose ξ hξ using hmv
  have hξt : Tendsto ξ atTop atTop := tendsto_atTop_mono' _
    (by filter_upwards [eventually_ge_atTop s₀] with s hs using (hξ s hs).1) tendsto_id
  have h1 : Tendsto (fun s => g (s + 1) - g s) atTop (𝓝 L) := by
    refine (hL.comp hξt).congr' ?_
    filter_upwards [eventually_ge_atTop s₀] with s hs
    simp only [Function.comp_apply, (hξ s hs).2]
  have h2 : Tendsto (fun s => g (s + 1) - g s) atTop (𝓝 0) := by
    simpa using (hc.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub hc
  exact tendsto_nhds_unique h1 h2

/-- The limit of a convergent solution is a critical point. -/
theorem gradient_limit_eq_zero (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x) (hxs : xs ∈ O)
    (hlim : Tendsto x atTop (𝓝 xs)) : gradient F xs = 0 := by
  ext i
  have h1 : ∀ᶠ t in atTop, HasDerivAt (fun t => x t i) ((-gradient F (x t)) i) t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (EuclideanSpace.proj i : Point n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)
  have h2 : Tendsto (fun t => x t i) atTop (𝓝 (xs i)) :=
    ((EuclideanSpace.proj i : Point n →L[ℝ] ℝ).continuous.tendsto _).comp hlim
  have h3 : Tendsto (fun t => (-gradient F (x t)) i) atTop (𝓝 ((-gradient F xs) i)) :=
    ((EuclideanSpace.proj i : Point n →L[ℝ] ℝ).continuous.tendsto _).comp
      (((analytic_gradient hF xs hxs).continuousAt.tendsto.comp hlim).neg)
  have := limit_deriv_eq_zero h1 h2 h3
  simpa using this

/-- The energy identity along a solution. -/
theorem energy_deriv (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => F (x t)) (-‖gradient F (x t)‖ ^ 2) t := by
  have h1 : HasGradientAt F (gradient F (x t)) (x t) :=
    (hF (x t) (hx.mem t ht.le)).differentiableAt.hasGradientAt
  have h2 := h1.hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)
  refine h2.congr_deriv ?_
  show ⟪gradient F (x t), -gradient F (x t)⟫ = _
  rw [inner_neg_right, real_inner_self_eq_norm_sq]

/-- Łojasiewicz's argument: a convergent solution approaches its limit at a power rate. -/
theorem power_rate (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x) (hxs : xs ∈ O)
    (hlim : Tendsto x atTop (𝓝 xs)) (hloj : LojasiewiczAt F xs) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ‖x t - xs‖ ≤ C * (1 + t) ^ (-ρ) := by
  obtain ⟨c, hc, θ, ⟨hθ1, hθ2⟩, hineq⟩ := hloj
  let e : ℝ → ℝ := fun t => F (x t) - F xs
  have hed : ∀ t > 0, HasDerivAt e (-‖gradient F (x t)‖ ^ 2) t := fun t ht =>
    (energy_deriv hF hx ht).sub_const _
  have hanti : AntitoneOn e (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => (hed t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hed t (by simpa using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [(hed t (by simpa using ht)).deriv]
    simp
  have helim : Tendsto e atTop (𝓝 0) := by
    simpa [e] using ((hF xs hxs).continuousAt.tendsto.comp hlim).sub_const (F xs)
  have he0 : ∀ t > 0, 0 ≤ e t := fun t ht =>
    le_of_tendsto helim (by
      filter_upwards [eventually_ge_atTop t] with r hr
      exact hanti ht (ht.trans_le hr) hr)
  have hθ' : 0 < (1 - θ) / (2 * θ - 1) := by
    apply div_pos <;> linarith
  by_cases hstop : ∃ t₁ > 0, e t₁ = 0
  · -- the trajectory is eventually stationary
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
    have h4 : ∀ t > t₁, x t = xs := by
      intro t ht
      have h5 : ∀ r ≥ t, x r = x t := by
        intro r hr
        have h6 : ∀ u ∈ Ioi t₁, HasDerivAt x 0 u := fun u hu => by
          have := hx.hasDerivAt (ht₁.trans hu)
          rwa [h3 u hu, neg_zero] at this
        exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
          (fun u hu => (h6 u hu).differentiableAt.differentiableWithinAt)
          (fun u hu => (h6 u hu).deriv) (ht.trans_le hr) ht
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop t] with r hr using (h5 r hr).symm)) hlim
    refine ⟨1, one_pos, 1, one_pos, ?_⟩
    filter_upwards [eventually_gt_atTop t₁] with t ht
    rw [h4 t ht, sub_self, norm_zero, one_mul]
    exact Real.rpow_nonneg (by linarith) _
  push Not at hstop
  have hepos : ∀ t > 0, 0 < e t := fun t ht => lt_of_le_of_ne (he0 t ht) (Ne.symm (hstop t ht))
  obtain ⟨T, hT0, hT⟩ : ∃ T > 0, ∀ t ≥ T, c * e t ^ θ ≤ ‖gradient F (x t)‖ := by
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((hlim.eventually hineq).and (eventually_gt_atTop 0))
    refine ⟨max T 1, by positivity, fun t ht => ?_⟩
    have h1 := hT t ((le_max_left _ _).trans ht)
    have h2 := h1.1
    rwa [abs_of_nonneg (he0 t h1.2)] at h2
  -- the length estimate
  have hφd : ∀ t > 0, HasDerivAt (fun t => e t ^ (1 - θ))
      (-‖gradient F (x t)‖ ^ 2 * (1 - θ) * e t ^ ((1 - θ) - 1)) t := fun t ht =>
    (hed t ht).rpow_const (Or.inl (hepos t ht).ne')
  have hlen : ∀ t ≥ T, ‖x t - xs‖ ≤ (c * (1 - θ))⁻¹ * e t ^ (1 - θ) := by
    intro t ht
    have ht0 : 0 < t := hT0.trans_le ht
    have hcθ : 0 < c * (1 - θ) := mul_pos hc (by linarith)
    have h1 : ∀ r ≥ t, ‖x r - x t‖ ≤ (c * (1 - θ))⁻¹ * (e t ^ (1 - θ) - e r ^ (1 - θ)) := by
      intro r hr
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := t) (b := r)
        (f := fun u => x u - x t) (f' := fun u => -gradient F (x u))
        (B := fun u => (c * (1 - θ))⁻¹ * (e t ^ (1 - θ) - e u ^ (1 - θ)))
        (B' := fun u => (c * (1 - θ))⁻¹ * (‖gradient F (x u)‖ ^ 2 * (1 - θ) * e u ^ ((1 - θ) - 1)))
        (fun u hu => ((hx.hasDerivAt (ht0.trans_le hu.1)).sub_const _).continuousAt.continuousWithinAt)
        (fun u hu => ((hx.hasDerivAt (ht0.trans_le hu.1)).sub_const _).hasDerivWithinAt)
        (by simp) (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_) (Set.right_mem_Icc.2 hr)
      · exact ContinuousAt.continuousWithinAt (continuousAt_const.mul
          (continuousAt_const.sub (hφd u (ht0.trans_le hu.1)).continuousAt))
      · have h2 : HasDerivAt (fun u => (c * (1 - θ))⁻¹ * (e t ^ (1 - θ) - e u ^ (1 - θ)))
            ((c * (1 - θ))⁻¹ * (‖gradient F (x u)‖ ^ 2 * (1 - θ) * e u ^ ((1 - θ) - 1))) u := by
          have h3 := ((hφd u (ht0.trans_le hu.1)).const_sub (e t ^ (1 - θ))).const_mul (c * (1 - θ))⁻¹
          refine h3.congr_deriv ?_
          ring
        exact h2.hasDerivWithinAt
      · have hu0 : 0 < u := ht0.trans_le hu.1
        have h2 := hT u (ht.trans hu.1)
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
    have h2 : Tendsto (fun r => ‖x r - x t‖) atTop (𝓝 ‖xs - x t‖) := (hlim.sub_const (x t)).norm
    rw [norm_sub_rev]
    refine le_of_tendsto h2 ?_
    filter_upwards [eventually_ge_atTop t] with r hr
    refine (h1 r hr).trans ?_
    have h3 : 0 ≤ e r ^ (1 - θ) := Real.rpow_nonneg (he0 r (ht0.trans_le hr)) _
    have h4 : 0 ≤ (c * (1 - θ))⁻¹ := (inv_pos.2 hcθ).le
    nlinarith
  -- the energy estimate
  let κ : ℝ := c ^ 2 * (2 * θ - 1)
  have hκ : 0 < κ := mul_pos (pow_pos hc 2) (by linarith)
  have hψ : ∀ t ≥ T, κ * (t - T) ≤ e t ^ (1 - 2 * θ) := by
    intro t ht
    have hψd : ∀ u > 0, HasDerivAt (fun u => e u ^ (1 - 2 * θ))
        (-‖gradient F (x u)‖ ^ 2 * (1 - 2 * θ) * e u ^ ((1 - 2 * θ) - 1)) u := fun u hu =>
      (hed u hu).rpow_const (Or.inl (hepos u hu).ne')
    have h1 : κ * (t - T) ≤ e t ^ (1 - 2 * θ) - e T ^ (1 - 2 * θ) := by
      refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Ici T)
        (fun u hu => (hψd u (hT0.trans_le hu)).continuousAt.continuousWithinAt)
        (fun u hu => (hψd u (hT0.trans (by simpa using hu))).differentiableAt.differentiableWithinAt)
        (fun u hu => ?_) T (Set.mem_Ici.2 le_rfl) t ht ht
      have hu' : T < u := by simpa using hu
      have hu0 : 0 < u := hT0.trans hu'
      rw [(hψd u hu0).deriv]
      have h2 := hT u hu'.le
      have h3 := hepos u hu0
      have h4 : (1 - 2 * θ) - 1 = -(θ + θ) := by ring
      have h5 : 0 < e u ^ θ := Real.rpow_pos_of_pos h3 _
      rw [h4, Real.rpow_neg h3.le, Real.rpow_add h3]
      have h6 : (c * e u ^ θ) ^ 2 ≤ ‖gradient F (x u)‖ ^ 2 :=
        pow_le_pow_left₀ (mul_pos hc h5).le h2 2
      have h7 : -‖gradient F (x u)‖ ^ 2 * (1 - 2 * θ) * (e u ^ θ * e u ^ θ)⁻¹ =
          (2 * θ - 1) * (‖gradient F (x u)‖ ^ 2 / (e u ^ θ) ^ 2) := by
        field_simp; ring
      rw [h7]
      have h8 : c ^ 2 ≤ ‖gradient F (x u)‖ ^ 2 / (e u ^ θ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      calc κ = (2 * θ - 1) * c ^ 2 := by simp only [κ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by linarith)
    have h2 : 0 ≤ e T ^ (1 - 2 * θ) := Real.rpow_nonneg (he0 T hT0) _
    linarith
  -- combination
  let ρ : ℝ := (1 - θ) / (2 * θ - 1)
  have hcθ : 0 < c * (1 - θ) := mul_pos hc (by linarith)
  refine ⟨ρ, hθ', (c * (1 - θ))⁻¹ * (κ / 2) ^ (-ρ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * T + 1)] with t ht
  have htT : T ≤ t := by linarith
  have ht0 : 0 < t := hT0.trans_le htT
  have h1 : κ / 2 * (1 + t) ≤ e t ^ (1 - 2 * θ) := by
    refine le_trans ?_ (hψ t htT)
    nlinarith
  have h2 : e t ^ (1 - θ) = (e t ^ (1 - 2 * θ)) ^ (-ρ) := by
    rw [← Real.rpow_mul (he0 t ht0)]
    congr 1
    have h5 : 2 * θ - 1 ≠ 0 := by linarith
    have h6 : (2 * θ - 1) * ρ = 1 - θ := by simp only [ρ]; field_simp
    linarith
  have h3 : (e t ^ (1 - 2 * θ)) ^ (-ρ) ≤ (κ / 2 * (1 + t)) ^ (-ρ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by simp only [ρ]; linarith)
  calc ‖x t - xs‖ ≤ (c * (1 - θ))⁻¹ * e t ^ (1 - θ) := hlen t htT
    _ ≤ (c * (1 - θ))⁻¹ * (κ / 2 * (1 + t)) ^ (-ρ) := by
        rw [h2]; exact mul_le_mul_of_nonneg_left h3 (inv_pos.2 hcθ).le
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring

end LinearFlow
