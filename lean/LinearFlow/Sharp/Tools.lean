module

public import LinearFlow.TheoremA
public import LinearFlow.Packing.Hausdorff

/-!
# Tools for Proposition 9.4

* the dimension of a relatively open subset of a linear subspace;
* a flow with a symmetry preserves the fixed points of the symmetry;
* the differences of the squared norms of the factors are constant;
* a lower bound for the Hessian from a cubic lower bound for the function;
* an upper bound for the largest eigenvalue.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp MeasureTheory
open DefinableGradient
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace LinearFlow

variable {n : ℕ}

/-- A nonempty relatively open subset of the common kernel of `k` independent linear forms has
dimension `n - k`. -/
theorem dimH_relOpen {k : ℕ} (L : Point n →L[ℝ] (Fin k → ℝ)) (hL : Function.Surjective L)
    {U : Set (Point n)} (hU : IsOpen U) (hne : ∃ W ∈ U, L W = 0) :
    dimH (U ∩ {W | L W = 0}) = ((n - k : ℕ) : ℝ≥0∞) := by
  let E : Submodule ℝ (Point n) := LinearMap.ker (L : Point n →ₗ[ℝ] (Fin k → ℝ))
  have h1 : U ∩ {W | L W = 0} = ((↑) : E → Point n) '' (((↑) : E → Point n) ⁻¹' U) := by
    ext W
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨W, h2⟩, h1, rfl⟩
    · rintro ⟨⟨W', h2⟩, h1, rfl⟩; exact ⟨h1, h2⟩
  have h2 : Isometry ((↑) : E → Point n) := isometry_subtypeVal
  have h3 : (interior (((↑) : E → Point n) ⁻¹' U)).Nonempty := by
    rw [(hU.preimage continuous_subtypeVal).interior_eq]
    obtain ⟨W, hW, h0⟩ := hne
    exact ⟨⟨W, h0⟩, hW⟩
  rw [h1, h2.dimH_image, Real.dimH_of_nonempty_interior h3]
  have h4 := LinearMap.finrank_range_add_finrank_ker (L : Point n →ₗ[ℝ] (Fin k → ℝ))
  rw [LinearMap.range_eq_top.2 hL, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    finrank_euclideanSpace_fin] at h4
  have h5 : Module.finrank ℝ E = n - k := by
    show Module.finrank ℝ (LinearMap.ker (L : Point n →ₗ[ℝ] (Fin k → ℝ))) = n - k
    omega
  rw [h5]

/-- A symmetry of `F` maps solutions to solutions. So the fixed points of the symmetry are
invariant. -/
theorem flow_fixed {F : Point n → ℝ} (hF : AnalyticOnNhd ℝ F univ) (σ : Point n ≃ₗᵢ[ℝ] Point n)
    (hσ : ∀ W, F (σ W) = F W) {x : ℝ → Point n} (hx : IsFlowLine F univ x) (h0 : σ (x 0) = x 0) {t : ℝ}
    (ht : 0 ≤ t) : σ (x t) = x t := by
  have hgrad : ∀ W, σ (gradient F W) = gradient F (σ W) := by
    intro W
    have h1 : HasFDerivAt F (fderiv ℝ F W) W := (hF W (mem_univ _)).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt F ((fderiv ℝ F (σ W)).comp (σ.toContinuousLinearEquiv : Point n →L[ℝ] Point n)) W := by
      have h3 := ((hF (σ W) (mem_univ _)).differentiableAt.hasFDerivAt).comp W
        (σ.toContinuousLinearEquiv : Point n →L[ℝ] Point n).hasFDerivAt
      exact h3.congr_of_eventuallyEq (Eventually.of_forall fun V => (hσ V).symm)
    have h4 := h1.unique h2
    have h5 : ∀ V η, ⟪gradient F V, η⟫ = fderiv ℝ F V η := fun V η => InnerProductSpace.toDual_symm_apply
    refine ext_inner_right ℝ fun ξ => ?_
    rw [σ.inner_map_eq_flip, h5, h5, h4]
    show fderiv ℝ F (σ W) (σ (σ.symm ξ)) = _
    rw [σ.apply_symm_apply]
  have h1 : IsFlowLine F univ fun t => σ (x t) := by
    refine ⟨fun _ _ => mem_univ _, fun t ht => ?_⟩
    have h2 := (σ.toContinuousLinearEquiv : Point n →L[ℝ] Point n).hasFDerivAt.comp_hasDerivWithinAt t
      (hx.deriv t ht)
    refine h2.congr_deriv ?_
    show σ (-gradient F (x t)) = -gradient F (σ (x t))
    rw [map_neg, hgrad]
  exact h1.unique hF hx h0 ht

/-- If `F` has a cubic lower bound `F(W + s ξ) ≥ F(W) + s³ r(s)` on a line, its second derivative on
the line is nonnegative. -/
theorem hessian_nonneg_of_cubic {F : Point n → ℝ} (hF : AnalyticOnNhd ℝ F univ) {W ξ : Point n}
    {r : ℝ → ℝ} (hr : ContinuousAt r 0) (h : ∀ s : ℝ, F W + s ^ 3 * r s ≤ F (W + s • ξ)) :
    0 ≤ ⟪fderiv ℝ (gradient F) W ξ, ξ⟫ := by
  rw [inner_hessian hF (mem_univ W)]
  set q := fderiv ℝ (fderiv ℝ F) W ξ ξ with hq
  by_contra hneg
  push Not at hneg
  let φ : ℝ → ℝ := fun s => F (W + s • ξ)
  let D : ℝ → ℝ := fun s => fderiv ℝ F (W + s • ξ) ξ
  have hline : ∀ a : ℝ, HasDerivAt (fun a : ℝ => W + a • ξ) ξ a := fun a => by
    simpa using ((hasDerivAt_id a).smul_const ξ).const_add W
  have hφ : ∀ s, HasDerivAt φ (D s) s := fun s =>
    ((hF _ (mem_univ _)).differentiableAt.hasFDerivAt).comp_hasDerivAt s (hline s)
  have hD : HasDerivAt D q 0 := by
    have e2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) W) (W + (0:ℝ) • ξ) := by
      rw [zero_smul, add_zero]
      exact (hF.fderiv W (mem_univ W)).differentiableAt.hasFDerivAt
    have e3 : HasDerivAt (fun a : ℝ => fderiv ℝ F (W + a • ξ)) (fderiv ℝ (fderiv ℝ F) W ξ) 0 :=
      e2.comp_hasDerivAt (0:ℝ) (hline 0)
    simpa using e3.clm_apply (hasDerivAt_const (0:ℝ) ξ)
  -- the derivative of `φ(s) + φ(-s)` is at most `q s` for small `s > 0`
  have h1 : ∀ᶠ s in 𝓝 (0:ℝ), |D s - D 0 - s * q| ≤ -q / 4 * |s| := by
    have h2 := hasDerivAt_iff_isLittleO.1 hD
    have h3 := h2.def (by linarith : 0 < -q / 4)
    filter_upwards [h3] with s hs
    simpa [Real.norm_eq_abs, smul_eq_mul] using hs
  have h2 : ∀ᶠ s in 𝓝 (0:ℝ), |D (-s) - D 0 - (-s) * q| ≤ -q / 4 * |-s| := by
    have : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℝ)).tendsto 0
    exact this.eventually h1
  have h3 : ∀ᶠ s in 𝓝 (0:ℝ), q / 2 < s * (r s - r (-s)) := by
    have h4 : ContinuousAt (fun s => s * (r s - r (-s))) 0 := by
      have h5 : ContinuousAt (fun s => r (-s)) 0 :=
        ContinuousAt.comp (g := r) (f := fun s : ℝ => -s) (by simpa using hr) continuous_neg.continuousAt
      exact continuousAt_id.mul (hr.sub h5)
    refine h4.eventually_const_lt ?_
    simp only [zero_mul]; linarith
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  let u : ℝ → ℝ := fun s => φ s + φ (-s) - q / 2 * s ^ 2
  have hu : ∀ s, HasDerivAt u (D s - D (-s) - q * s) s := fun s => by
    have e1 : HasDerivAt (fun s => φ (-s)) (D (-s) * -1) s := (hφ (-s)).comp s (hasDerivAt_neg s)
    refine (((hφ s).add e1).sub ((hasDerivAt_pow 2 s).const_mul (q / 2))).congr_deriv ?_
    norm_num; ring
  have hanti : AntitoneOn u (Icc 0 (δ / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s _ => (hu s).continuousAt.continuousWithinAt)
      (fun s _ => (hu s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    obtain ⟨e1, e2, -⟩ := hall (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2])
    rw [(hu s).deriv]
    rw [abs_neg, abs_of_pos hs.1] at e2
    rw [abs_of_pos hs.1] at e1
    have e3 := (abs_le.1 e1).2
    have e4 := (abs_le.1 e2).1
    nlinarith [hs.1]
  have hs0 : 0 < δ / 2 := by linarith
  have h4 := hanti (left_mem_Icc.2 hs0.le) (right_mem_Icc.2 hs0.le) hs0.le
  obtain ⟨-, -, h5⟩ := hall (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; linarith)
  have h6 := h (δ / 2)
  have h7 := h (-(δ / 2))
  have h8 : φ 0 = F W := by simp [φ]
  simp only [u, neg_zero, h8] at h4
  have h9 : (δ / 2) ^ 2 * ((δ / 2) * (r (δ / 2) - r (-(δ / 2)))) ≤ (δ / 2) ^ 2 * (q / 2) := by
    have e1 : φ (δ / 2) = F (W + (δ / 2) • ξ) := rfl
    have e2 : φ (-(δ / 2)) = F (W + (-(δ / 2)) • ξ) := rfl
    rw [← e1] at h6
    rw [← e2] at h7
    nlinarith
  have h10 := lt_of_lt_of_le h5 (le_of_mul_le_mul_left h9 (by positivity))
  exact lt_irrefl _ h10

/-- A lower bound for the Hessian gives an upper bound for the largest eigenvalue. -/
theorem topEig_le {F : Point n → ℝ} (hn : 0 < n) (hF : AnalyticOnNhd ℝ F univ) {x : ℝ → Point n} {t C : ℝ}
    (ht : 0 ≤ t) (h : ∀ ξ, -(C * ‖ξ‖ ^ 2) ≤ ⟪fderiv ℝ (gradient F) (x t) ξ, ξ⟫) :
    topEig F x t ≤ (1 + t) * C := by
  have h1 := isGreatest_ordEig hn (scaledHessian_symmetric (x := x) (t := t) hF (mem_univ _))
  have h2 : topEig F x t ∈ {μ : ℝ | ∃ v : Point n, v ≠ 0 ∧ scaledHessian F x t v = μ • v} := by
    have : topEig F x t = _ := h1.csSup_eq
    rw [this]; exact h1.1
  obtain ⟨v, hv, h3⟩ := h2
  have h4 : ⟪scaledHessian F x t v, v⟫ = topEig F x t * ‖v‖ ^ 2 := by
    rw [h3, inner_smul_left, real_inner_self_eq_norm_sq]; rfl
  have h5 : ⟪scaledHessian F x t v, v⟫ = -((1 + t) * ⟪fderiv ℝ (gradient F) (x t) v, v⟫) := by
    simp only [scaledHessian, _root_.neg_apply, _root_.smul_apply, inner_neg_left, inner_smul_left, conj_trivial]
  have h6 : topEig F x t * ‖v‖ ^ 2 ≤ (1 + t) * C * ‖v‖ ^ 2 := by
    rw [← h4, h5]
    nlinarith [mul_le_mul_of_nonneg_left (h v) (by linarith : 0 ≤ 1 + t)]
  exact le_of_mul_le_mul_right h6 (by positivity)

variable {d : ℕ → ℕ} {N p : ℕ}

theorem hat_one (A : Chain d) : hat 1 A = A := by
  funext i
  cases i with
  | zero => rw [hat_zero, Matrix.mul_one]
  | succ i => rw [hat_succ]

/-- The differences of the squared Frobenius norms of the factors are constant. This is the trace of
the invariants (7.1). -/
theorem ip_const {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d N)) (Fin p) ℝ}
    {x : ℝ → Point (nPar d N)} (hx : IsFlowLine (loss X Y) univ x) {i : ℕ} (hi : i < N) {t : ℝ} (ht : 0 ≤ t) :
    ip (fac (x t) i) (fac (x t) i) - ip (fac (x t) 0) (fac (x t) 0) =
      ip (fac (x 0) i) (fac (x 0) i) - ip (fac (x 0) 0) (fac (x 0) 0) := by
  have hslow : IsSlowFlow X Y (fun _ => 1) x := ⟨fun _ => zero_le_one, fun t ht => by
    simpa using hx.deriv t ht⟩
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := hslow.inv_const (P := 1) (Matrix.one_mul X) Matrix.transpose_one hi ht
    rw [hat_one, hat_one] at h1
    have h2 : ∀ A : Chain d, Matrix.trace (inv A i) = ip (A (i + 1)) (A (i + 1)) - ip (A i) (A i) := by
      intro A
      rw [inv, Matrix.trace_sub, ip_eq_trace, ip_eq_trace, Matrix.trace_mul_comm (A i)]
    have h3 := congrArg Matrix.trace h1
    rw [h2, h2] at h3
    have h4 := ih (by omega)
    linarith

/-- The limit of a trajectory in a closed set. -/
theorem mem_of_limit {x : ℝ → Point n} {Ws : Point n} (hlim : Tendsto x atTop (𝓝 Ws)) {K : Set (Point n)}
    (hK : IsClosed K) (h : ∀ t, 0 ≤ t → x t ∈ K) : Ws ∈ K :=
  hK.mem_of_tendsto hlim (by filter_upwards [eventually_ge_atTop 0] with t ht using h t ht)

/-- A continuous function on `[0,∞)` without zeros that is positive at `0` is positive. -/
theorem pos_of_ne_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (h0 : 0 < f 0) (hne : ∀ t, 0 ≤ t → f t ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 < f t := by
  by_contra h
  push Not at h
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht (hf.mono Icc_subset_Ici_self) ⟨h, h0.le⟩
  exact hne s hs.1 hs0

end LinearFlow
