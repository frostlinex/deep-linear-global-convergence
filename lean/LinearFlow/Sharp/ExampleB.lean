module

public import LinearFlow.TheoremBAnalytic
public import LinearFlow.Sharp.Tools

/-!
# Example 2.3: the bound of Theorem B is attained with `k = 2` and `ℓ = 1`

On `ℝ⁴` let `F = x₂⁶/6 - x₀² x₂²/2 - x₁² x₂⁴/2`, with coordinates counted from `0`. The solutions on the
`x₂`-axis are `x₂(t) = a (1 + 4 a⁴ t)^{-1/4}`. The ordered eigenvalues of `-(1+t) D²F` along them have the
limits `+∞, 1/4, 0, -5/4`, so `k₊ = 2`, and the neutral subspace is the `x₃`-axis. With
`𝓗 = {x₃}` and `ℓ = 1` Theorem B gives the bound `4 - 2 - 1 = 1`, and the `x₂`-axis without the origin
consists of such starts. This tests the definitions of `kPlus`, `neutralSubspace` and `EndpointCondition`.
-/

@[expose] public section


open Set Filter Topology WithLp MvPolynomial
open DefinableGradient
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace LinearFlow
namespace ExampleB

/-- The function of the example, as a polynomial. -/
def poly : MvPolynomial (Fin 4) ℝ :=
  C (1 / 6) * X 2 ^ 6 - C (1 / 2) * X 0 ^ 2 * X 2 ^ 2 - C (1 / 2) * X 1 ^ 2 * X 2 ^ 4

/-- The function of the example. -/
def F (x : Point 4) : ℝ := eval x.ofLp poly

theorem F_eq (x : Point 4) : F x = 1 / 6 * x 2 ^ 6 - 1 / 2 * x 0 ^ 2 * x 2 ^ 2 - 1 / 2 * x 1 ^ 2 * x 2 ^ 4 := by
  simp [F, poly]

theorem analytic_F : AnalyticOnNhd ℝ F univ := (polyClosed_analytic univ).eval poly

/-- The gradient. -/
def G (x : Point 4) : Point 4 :=
  toLp 2 ![-(x 0 * x 2 ^ 2), -(x 1 * x 2 ^ 4), x 2 ^ 5 - x 0 ^ 2 * x 2 - 2 * x 1 ^ 2 * x 2 ^ 3, 0]

/-- The coordinates. -/
def co (i : Fin 4) : Point 4 →L[ℝ] ℝ := EuclideanSpace.proj i

theorem gradient_F : gradient F = G := by
  funext x
  have h : ∀ i, HasFDerivAt (fun x : Point 4 => x i) (co i) x := fun i => (co i).hasFDerivAt
  have h1 := ((((h 2).pow 6).const_mul (1 / 6 : ℝ)).sub (((h 0).pow 2).const_mul (1 / 2 : ℝ) |>.mul ((h 2).pow 2))).sub
    (((h 1).pow 2).const_mul (1 / 2 : ℝ) |>.mul ((h 2).pow 4))
  have h2 := h1.congr_of_eventuallyEq (Eventually.of_forall fun x => F_eq x)
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h2.congr_fderiv ?_
  ext v
  simp [co, G, PiLp.inner_apply, Fin.sum_univ_four]
  ring

/-- The unit vectors. -/
def u (i : Fin 4) : Point 4 := EuclideanSpace.single i 1

/-- The Hessian at a point of the `x₂`-axis. -/
theorem hessian_axis (b : ℝ) (v : Point 4) : fderiv ℝ (gradient F) (b • u 2) v =
    toLp 2 ![-(b ^ 2) * v 0, -(b ^ 4) * v 1, 5 * b ^ 4 * v 2, 0] := by
  have hx0 : (b • u 2 : Point 4) 0 = 0 := by simp [u]
  have hx1 : (b • u 2 : Point 4) 1 = 0 := by simp [u]
  have hx2 : (b • u 2 : Point 4) 2 = b := by simp [u]
  have hd : DifferentiableAt ℝ (gradient F) (b • u 2) := (analytic_gradient analytic_F _ (mem_univ _)).differentiableAt
  have h1 : HasDerivAt (fun s : ℝ => gradient F (b • u 2 + s • v)) (fderiv ℝ (gradient F) (b • u 2) v) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => b • u 2 + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add (b • u 2)
    have h3 : HasFDerivAt (gradient F) (fderiv ℝ (gradient F) (b • u 2)) (b • u 2 + (0:ℝ) • v) := by
      simpa using hd.hasFDerivAt
    exact h3.comp_hasDerivAt (0:ℝ) h2
  have hl : ∀ c w : ℝ, HasDerivAt (fun s : ℝ => c + s * w) w 0 := fun c w => by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const w).const_add c
  have h4 : HasDerivAt (fun s : ℝ => gradient F (b • u 2 + s • v))
      (toLp 2 ![-(b ^ 2) * v 0, -(b ^ 4) * v 1, 5 * b ^ 4 * v 2, 0] : Point 4) 0 := by
    rw [gradient_F]
    have h5 : HasDerivAt (fun (s : ℝ) (i : Fin 4) => G (b • u 2 + s • v) i)
        (![-(b ^ 2) * v 0, -(b ^ 4) * v 1, 5 * b ^ 4 * v 2, 0]) 0 := by
      refine hasDerivAt_pi.2 fun i => ?_
      have e : ∀ s : ℝ, (b • u 2 + s • v : Point 4) 0 = 0 + s * v 0 ∧ (b • u 2 + s • v : Point 4) 1 = 0 + s * v 1 ∧
          (b • u 2 + s • v : Point 4) 2 = b + s * v 2 := fun s => by simp [u]
      fin_cases i
      · refine (((hl 0 (v 0)).mul ((hl b (v 2)).pow 2)).neg.congr_of_eventuallyEq
          (Eventually.of_forall fun s => ?_)).congr_deriv ?_
        · show G (b • u 2 + s • v) 0 = _
          simp only [G, (e s).1, (e s).2.2]; rfl
        · simp; ring
      · refine (((hl 0 (v 1)).mul ((hl b (v 2)).pow 4)).neg.congr_of_eventuallyEq
          (Eventually.of_forall fun s => ?_)).congr_deriv ?_
        · show G (b • u 2 + s • v) 1 = _
          simp only [G, (e s).2.1, (e s).2.2]; rfl
        · simp; ring
      · refine ((((hl b (v 2)).pow 5).sub (((hl 0 (v 0)).pow 2).mul (hl b (v 2)))).sub
          ((((hl 0 (v 1)).pow 2).const_mul 2).mul ((hl b (v 2)).pow 3)) |>.congr_of_eventuallyEq
          (Eventually.of_forall fun s => ?_)).congr_deriv ?_
        · show G (b • u 2 + s • v) 2 = _
          simp only [G, (e s).1, (e s).2.1, (e s).2.2]; rfl
        · simp
      · exact hasDerivAt_const (0:ℝ) (0:ℝ)
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm :
      (Fin 4 → ℝ) →L[ℝ] Point 4).hasFDerivAt.comp_hasDerivAt (0:ℝ) h5
  exact h1.unique h4

/-- `D²F` vanishes at the limit point `0`. -/
theorem hessian_zero : fderiv ℝ (gradient F) 0 = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h := hessian_axis 0 v
  rw [zero_smul] at h
  rw [h]
  ext i
  fin_cases i <;> simp

/-! ### The solutions on the axis -/

/-- `a (1 + 4 a⁴ t)^{-1/4}`. -/
def b (a t : ℝ) : ℝ := a * (1 + 4 * a ^ 4 * t) ^ (-(1 / 4) : ℝ)

/-- The solution on the axis. -/
def x (a t : ℝ) : Point 4 := b a t • u 2

theorem base_pos (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + 4 * a ^ 4 * t := by positivity

theorem b_pow_four (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : b a t ^ 4 = a ^ 4 / (1 + 4 * a ^ 4 * t) := by
  have h := base_pos a ht
  rw [b, mul_pow, ← Real.rpow_mul_natCast h.le]
  norm_num [Real.rpow_neg_one, div_eq_mul_inv]

theorem b_deriv (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (b a) (-(b a t ^ 5)) t := by
  have h := base_pos a ht
  have h1 : HasDerivAt (fun t => 1 + 4 * a ^ 4 * t) (4 * a ^ 4) t := by
    simpa using ((hasDerivAt_id t).const_mul (4 * a ^ 4)).const_add 1
  have h2 := (h1.rpow_const (p := -(1 / 4)) (Or.inl h.ne')).const_mul a
  refine h2.congr_deriv ?_
  have h3 : b a t ^ 5 = b a t ^ 4 * b a t := by ring
  rw [h3, b_pow_four a ht, b, Real.rpow_sub_one h.ne']
  field_simp

theorem G_axis (c : ℝ) : G (c • u 2) = c ^ 5 • u 2 := by
  ext i
  fin_cases i <;> simp [G, u]

theorem isFlowLine_x (a : ℝ) : IsFlowLine F univ (x a) := by
  refine ⟨fun _ _ => mem_univ _, fun t ht => ?_⟩
  rw [gradient_F, x, G_axis, ← neg_smul]
  exact ((b_deriv a ht).smul_const (u 2)).hasDerivWithinAt

theorem b_sq_pos {a : ℝ} (ha : a ≠ 0) {t : ℝ} (ht : 0 ≤ t) : 0 < b a t ^ 2 := by
  have h : b a t ≠ 0 := mul_ne_zero ha (Real.rpow_pos_of_pos (base_pos a ht) _).ne'
  positivity

theorem tendsto_base {a : ℝ} (ha : a ≠ 0) : Tendsto (fun t : ℝ => 1 + 4 * a ^ 4 * t) atTop atTop :=
  tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by positivity))

theorem tendsto_b {a : ℝ} (ha : a ≠ 0) : Tendsto (b a) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 4)).comp (tendsto_base ha)).const_mul a
  rw [mul_zero] at h
  exact h

/-- `(1+t) x₂⁴ → 1/4`. -/
theorem tendsto_four {a : ℝ} (ha : a ≠ 0) : Tendsto (fun t => (1 + t) * b a t ^ 4) atTop (𝓝 (1 / 4)) := by
  have h1 : Tendsto (fun t : ℝ => 1 / 4 + (a ^ 4 - 1 / 4) / (1 + 4 * a ^ 4 * t)) atTop (𝓝 (1 / 4 + 0)) :=
    ((tendsto_base ha).const_div_atTop _).const_add _
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [b_pow_four a ht]
  have := (base_pos a ht).ne'
  field_simp
  ring

/-- `(1+t) x₂² → ∞`. -/
theorem tendsto_two {a : ℝ} (ha : a ≠ 0) : Tendsto (fun t => (1 + t) * b a t ^ 2) atTop atTop := by
  have h1 : Tendsto (fun t => (b a t ^ 2)⁻¹) atTop atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_b ha).pow 2, ?_⟩)
    filter_upwards [eventually_ge_atTop 0] with t ht using b_sq_pos ha ht
  refine ((tendsto_four ha).pos_mul_atTop (by norm_num) h1).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have := (b_sq_pos ha ht).ne'
  field_simp

/-! ### The eigenvalues along the solution -/

/-- The eigenvectors in the order of the eigenvalues. -/
def frame : Fin 4 → Point 4 := ![u 0, u 1, u 3, u 2]

/-- The ordered eigenvalues of `-(1+t) D²F`. -/
def mu (a t : ℝ) : Fin 4 → ℝ := ![(1 + t) * b a t ^ 2, (1 + t) * b a t ^ 4, 0, -(5 * ((1 + t) * b a t ^ 4))]

theorem scaledHessian_axis (a t : ℝ) (v : Point 4) : scaledHessian F (x a) t v =
    -((1 + t) • toLp 2 ![-(b a t ^ 2) * v 0, -(b a t ^ 4) * v 1, 5 * b a t ^ 4 * v 2, 0]) := by
  rw [← hessian_axis (b a t) v]; rfl

theorem isEigenframe {a : ℝ} (ha : a ≠ 0) :
    ∀ᶠ t in atTop, IsEigenframe (scaledHessian F (x a) t) frame (mu a t) := by
  have h1 : ∀ᶠ t in atTop, b a t ^ 2 < 1 := by
    have := (tendsto_b ha).pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact this.eventually_lt_const one_pos
  filter_upwards [h1, eventually_ge_atTop 0] with t h2 ht
  refine ⟨?_, fun i => ?_, ?_⟩
  · have h3 : Orthonormal ℝ (u : Fin 4 → Point 4) := EuclideanSpace.orthonormal_single
    have h4 : frame = u ∘ ![0, 1, 3, 2] := by funext i; fin_cases i <;> rfl
    rw [h4]
    exact h3.comp _ (by decide)
  · rw [scaledHessian_axis]
    ext j
    fin_cases i <;> fin_cases j <;> simp [frame, mu, u]; ring
  · have h3 := (b_sq_pos ha ht).le
    have h4 : b a t ^ 4 = b a t ^ 2 * b a t ^ 2 := by ring
    have h5 : b a t ^ 4 ≤ b a t ^ 2 := by rw [h4]; nlinarith
    have h6 : 0 ≤ (1 + t) * b a t ^ 4 := by positivity
    have h7 : (1 + t) * b a t ^ 4 ≤ (1 + t) * b a t ^ 2 := mul_le_mul_of_nonneg_left h5 (by linarith)
    refine Fin.antitone_iff_succ_le.2 fun i => ?_
    fin_cases i
    · exact h7
    · exact h6
    · show -(5 * ((1 + t) * b a t ^ 4)) ≤ 0
      linarith

theorem lam_eventually {a : ℝ} (ha : a ≠ 0) (i : Fin 4) : ∀ᶠ t in atTop, lam F (x a) i t = mu a t i := by
  filter_upwards [isEigenframe ha] with t ht
  exact (congrFun ht.eq_ordEig i).symm

theorem mem_zeroIdx {a : ℝ} (ha : a ≠ 0) : (2 : Fin 4) ∈ zeroIdx F (x a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [lam_eventually ha 2] with t ht using ht.symm

/-- The limits of the ordered eigenvalues are `+∞, 1/4, 0, -5/4`. -/
theorem lam_limits {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun t => (lam F (x a) 0 t : EReal)) atTop (𝓝 ⊤) ∧
      Tendsto (lam F (x a) 1) atTop (𝓝 (1 / 4)) ∧ Tendsto (lam F (x a) 2) atTop (𝓝 0) ∧
        Tendsto (lam F (x a) 3) atTop (𝓝 (-(5 * (1 / 4)))) := by
  refine ⟨?_, ?_, mem_zeroIdx ha, ?_⟩
  · refine (EReal.tendsto_coe_nhds_top_iff.2 (tendsto_two ha)).congr' ?_
    filter_upwards [lam_eventually ha 0] with t ht using by rw [ht]; rfl
  · refine (tendsto_four ha).congr' ?_
    filter_upwards [lam_eventually ha 1] with t ht using by rw [ht]; rfl
  · refine ((tendsto_four ha).const_mul 5).neg.congr' ?_
    filter_upwards [lam_eventually ha 3] with t ht using by rw [ht]; rfl

/-- `k₊ = 2`. -/
theorem kPlus_eq_two {a : ℝ} (ha : a ≠ 0) : kPlus F (x a) = 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := lam_limits ha
  have h4 : {i : Fin 4 | ∃ L : EReal, 0 < L ∧ Tendsto (fun t => (lam F (x a) i t : EReal)) atTop (𝓝 L)} =
      ({0, 1} : Set (Fin 4)) := by
    ext i
    constructor
    · rintro ⟨L, hL, hlim⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have := tendsto_nhds_unique hlim (EReal.tendsto_coe.2 h2)
        rw [this] at hL; exact absurd hL (by simp)
      · have := tendsto_nhds_unique hlim (EReal.tendsto_coe.2 h3)
        rw [this] at hL
        have h5 : (0:ℝ) < -(5 * (1 / 4)) := by exact_mod_cast hL
        norm_num at h5
    · rintro (rfl | rfl)
      · exact ⟨⊤, EReal.zero_lt_top, h0⟩
      · exact ⟨_, by exact_mod_cast (by norm_num : (0:ℝ) < 1 / 4), EReal.tendsto_coe.2 h1⟩
  rw [kPlus, h4]
  exact Set.ncard_pair (by decide)

/-- Only the third ordered eigenvalue has the limit `0`. -/
theorem zeroIdx_eq {a : ℝ} (ha : a ≠ 0) : zeroIdx F (x a) = {2} := by
  obtain ⟨h0, h1, h2, h3⟩ := lam_limits ha
  refine subset_antisymm (fun i hi => ?_) (singleton_subset_iff.2 h2)
  have hi' : Tendsto (lam F (x a) i) atTop (𝓝 0) := hi
  fin_cases i
  · exact absurd (tendsto_nhds_unique (EReal.tendsto_coe.2 hi') h0) (by simp)
  · have := tendsto_nhds_unique hi' h1; norm_num at this
  · rfl
  · have := tendsto_nhds_unique hi' h3; norm_num at this

/-- The coordinate `x₃` as a local function. -/
def h₃ : LocalFun (univ : Set (Point 4)) where
  dom := univ
  isOpen_dom := isOpen_univ
  dom_subset := subset_univ _
  toFun := co 3
  contDiffOn := (co 3).contDiff.contDiffOn

/-- The `x₃`-axis lies in the neutral subspace. -/
theorem u_mem_neutral {a : ℝ} (ha : a ≠ 0) : u 3 ∈ neutralSubspace F (x a) := by
  refine ⟨fun _ => u 3, ?_, tendsto_const_nhds⟩
  filter_upwards [isEigenframe ha, lam_eventually ha 2] with t h1 h2
  refine Submodule.subset_span ⟨2, mem_zeroIdx ha, ?_⟩
  rw [h2]; exact h1.apply 2

/-- The neutral subspace is the `x₃`-axis. -/
theorem neutralSubspace_eq {a : ℝ} (ha : a ≠ 0) : neutralSubspace F (x a) = Submodule.span ℝ {u 3} := by
  refine le_antisymm ?_ (Submodule.span_le.2 (singleton_subset_iff.2 (u_mem_neutral ha)))
  rintro v ⟨w, hw, hlim⟩
  -- the other coordinates of `w t` vanish for large `t`
  let K : Submodule ℝ (Point 4) :=
    LinearMap.ker (co 0 : Point 4 →ₗ[ℝ] ℝ) ⊓ LinearMap.ker (co 1 : Point 4 →ₗ[ℝ] ℝ) ⊓
      LinearMap.ker (co 2 : Point 4 →ₗ[ℝ] ℝ)
  have hK : ∀ᶠ t in atTop, w t ∈ K := by
    filter_upwards [hw, lam_eventually ha 2, eventually_ge_atTop 0] with t h1 h2 ht
    refine (Submodule.span_le.2 ?_ : zeroSpan F (x a) t ≤ K) h1
    rintro v ⟨i, hi, hv⟩
    rw [zeroIdx_eq ha, mem_singleton_iff] at hi
    subst hi
    rw [h2, scaledHessian_axis] at hv
    have hb := b_sq_pos ha ht
    have hb4 : 0 < b a t ^ 4 := by
      have : b a t ^ 4 = b a t ^ 2 * b a t ^ 2 := by ring
      rw [this]; positivity
    have ht' : 0 < 1 + t := by linarith
    have e0 := congrArg (fun z : Point 4 => z 0) hv
    have e1 := congrArg (fun z : Point 4 => z 1) hv
    have e2 := congrArg (fun z : Point 4 => z 2) hv
    simp [mu, ht'.ne', hb.ne', hb4.ne'] at e0 e1 e2
    exact ⟨⟨e0, e1⟩, e2⟩
  have hv : v ∈ K := K.isClosed_of_finiteDimensional.mem_of_tendsto hlim hK
  obtain ⟨⟨h0, h1⟩, h2⟩ := hv
  refine Submodule.mem_span_singleton.2 ⟨v 3, ?_⟩
  ext i
  fin_cases i
  · simpa [u] using (show v 0 = 0 from h0).symm
  · simpa [u] using (show v 1 = 0 from h1).symm
  · simpa [u] using (show v 2 = 0 from h2).symm
  · simp [u]

theorem isCompared {a : ℝ} (ha : a ≠ 0) : IsCompared F univ {h₃} 2 1 (x a) := by
  refine ⟨isFlowLine_x a, ⟨0, mem_univ _, ?_, fun _ => h₃, fun _ => rfl, fun _ => ⟨mem_univ _, map_zero (co 3)⟩, ?_⟩,
    kPlus_eq_two ha⟩
  · have h := (tendsto_b ha).smul_const (u 2)
    rw [zero_smul] at h
    exact h
  · refine linearIndependent_unique_iff.2 fun h => ?_
    have h1 := LinearMap.congr_fun h ⟨u 3, u_mem_neutral ha⟩
    have h2 : fderiv ℝ h₃.toFun 0 = co 3 := (co 3).fderiv
    have h3 : (fderiv ℝ h₃.toFun 0 : Point 4 →L[ℝ] ℝ) (u 3) = 0 := h1
    rw [h2] at h3
    simp [co, u] at h3

/-- **The bound of Theorem B is attained** in Example 2.3, with `k = 2` and `ℓ = 1`. -/
theorem dim_eq : dimH (startSet F univ {h₃} 2 1) = 1 ∧ dimP (startSet F univ {h₃} 2 1) = 1 := by
  obtain ⟨-, hP, hH⟩ := theoremB_polynomial poly {h₃} (countable_singleton _) 2 1
  norm_num at hP hH
  -- the axis without the origin
  let L : Point 4 →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi ![co 0, co 1, co 3]
  have hL : ∀ v : Point 4, L v = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 3 = 0 := fun v => by
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    · rintro ⟨h0, h1, h3⟩; funext i; fin_cases i
      · exact h0
      · exact h1
      · exact h3
  have hsurj : Function.Surjective L := fun c =>
    ⟨toLp 2 ![c 0, c 1, 0, c 2], by funext i; fin_cases i <;> rfl⟩
  have hU : IsOpen {v : Point 4 | v 2 ≠ 0} := isOpen_ne_fun (co 2).continuous continuous_const
  have h1 := dimH_relOpen L hsurj hU ⟨u 2, by simp [u], (hL _).2 (by simp [u])⟩
  have h2 : {v : Point 4 | v 2 ≠ 0} ∩ {v | L v = 0} ⊆ startSet F univ {h₃} 2 1 := by
    rintro v ⟨hv, h0⟩
    obtain ⟨e0, e1, e3⟩ := (hL v).1 h0
    refine ⟨x (v 2), isCompared hv, ?_⟩
    ext i
    fin_cases i <;> simp [x, b, u, e0, e1, e3]
  have h3 : (1 : ℝ≥0∞) ≤ dimH (startSet F univ {h₃} 2 1) := by
    have := h1.symm.le.trans (dimH_mono h2)
    simpa using this
  exact ⟨le_antisymm hH h3, le_antisymm hP (h3.trans (dimH_le_dimP _))⟩


end ExampleB
end LinearFlow
