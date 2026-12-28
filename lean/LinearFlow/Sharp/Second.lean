module

public import LinearFlow.Sharp.Narrow

/-!
# Proposition 9.4(b): the bound `n - 2` is attained

On the subspace `H = V = 0` the inner factor `w = A 1` satisfies `w' = -w (V₀ Θ' H₀)²`, where `Θ'` is the
product of the other inner factors. If all other factors are larger than `w` in absolute value at the
start, they stay away from zero, so `w → 0` exponentially. The Hessian is positive semidefinite where
`H = V = w = 0`, so `-(1+t) D²F` is at most `C (1+t) |w(t)| → 0` along the solution.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp MeasureTheory
open DefinableGradient
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ} {N : ℕ}

/-- The unit vector of the entry `A 1`. -/
def e1 (d : ℕ → ℕ) (N : ℕ) : Point (nPar d N) := vec N (one 1 (Matrix.of fun _ _ => 1))

namespace Narrow
variable (h : Narrow d N)
include h

theorem coord_e1 : (∀ b < 2, cH d N b (e1 d N) = 0) ∧ (∀ a < 2, cV d N a (e1 d N) = 0) ∧
    (∀ j, 1 < j → j < N - 1 → cW d N j (e1 d N) = 0) ∧ cW d N 1 (e1 d N) = 1 := by
  have h3 := h.three
  have key : ∀ i a b (hi : i < N) (ha : a < d (i + 1)) (hb : b < d i), i ≠ 1 → entL d N i a b (e1 d N) = 0 := by
    intro i a b hi ha hb hne
    rw [entL_apply _ hi ha hb, e1, vec_apply, one_ne hne]; rfl
  refine ⟨fun b hb => ?_, fun a ha => ?_, fun j h1 hj => ?_, ?_⟩
  · exact key _ _ _ (by omega) (h.pos _ (by omega)) (by rw [h.first]; exact hb) (by omega)
  · exact key _ _ _ (by omega) (by rw [show N - 1 + 1 = N by omega, h.last]; exact ha) (h.pos _ (by omega)) (by omega)
  · exact key _ _ _ (by omega) (h.pos _ (by omega)) (h.pos _ (by omega)) (by omega)
  · rw [cW, entL_apply _ (by omega) (h.pos _ (by omega)) (h.pos _ (by omega)), e1, vec_apply, one_same]; rfl

theorem inner_add (W : Point (nPar d N)) (s : ℝ) :
    inner d N 1 (W + s • e1 d N) = (cW d N 1 W + s) * inner d N 2 W := by
  have h3 := h.three
  obtain ⟨-, -, h4, h5⟩ := h.coord_e1
  rw [inner, Finset.prod_eq_prod_Ico_succ_bot (by omega : 1 < N - 1)]
  congr 1
  · rw [map_add, map_smul, h5, smul_eq_mul, mul_one]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have := Finset.mem_Ico.1 hj
    rw [map_add, map_smul, h4 j (by omega) this.2, smul_zero, add_zero]

theorem inner_eq (W : Point (nPar d N)) : inner d N 1 W = cW d N 1 W * inner d N 2 W := by
  have := h.inner_add W 0
  simpa using this

/-- The partial derivative in the entry `A 1`. -/
theorem gradient_e1 (W : Point (nPar d N)) (h0 : cH d N 0 W = 0) (h1 : cV d N 0 W = 0) :
    cW d N 1 (gradient (loss (dataX d) (dataY d N)) W) =
      cW d N 1 W * (cV d N 1 W * inner d N 2 W * cH d N 1 W) ^ 2 := by
  have h3 := h.three
  obtain ⟨e2, e3, -, -⟩ := h.coord_e1
  have h4 := (deriv_of_quartic (analytic_loss (X := dataX d) (Y := dataY d N)) (W := W) (ξ := e1 d N)
    (c₀ := 1 / 2 * (1 + (cV d N 1 W * (cW d N 1 W * inner d N 2 W) * cH d N 1 W) ^ 2))
    (c₁ := cW d N 1 W * (cV d N 1 W * inner d N 2 W * cH d N 1 W) ^ 2)
    (c₂ := 1 / 2 * (cV d N 1 W * inner d N 2 W * cH d N 1 W) ^ 2) (c₃ := 0) (c₄ := 0) fun s => by
      rw [h.loss_eq, h.inner_add]
      simp only [map_add, map_smul, e2 0 (by norm_num), e2 1 (by norm_num), e3 0 (by norm_num), e3 1 (by norm_num),
        h0, h1, smul_zero, add_zero]
      ring).1
  rw [← h4, e1, ← vec_fac (gradient (loss (dataX d) (dataY d N)) W), inner_vec_one _ (by omega), vec_fac]
  have e : ip (fac (gradient (loss (dataX d) (dataY d N)) W) 1) (Matrix.of fun _ _ => 1) =
      ∑ a, ∑ b, fac (gradient (loss (dataX d) (dataY d N)) W) 1 a b * 1 := rfl
  rw [e, sum_one (h.mid (1 + 1) (by omega) (by omega)), sum_one (h.mid 1 (by omega) (by omega)), mul_one,
    fac_ent _ (by omega)]
  rfl

/-- At the points with `H = V = 0` and `A 1 = 0` the Hessian is positive semidefinite. -/
theorem hessian_nonneg (W : Point (nPar d N)) (h0 : cH d N 0 W = 0) (h1 : cV d N 0 W = 0)
    (h2 : cW d N 1 W = 0) (ξ : Point (nPar d N)) :
    0 ≤ ⟪fderiv ℝ (gradient (loss (dataX d) (dataY d N))) W ξ, ξ⟫ := by
  have h3 := h.three
  let r : ℝ → ℝ := fun s => -(cV d N 0 ξ * cW d N 1 ξ * inner d N 2 (W + s • ξ) * cH d N 0 ξ)
  have hr : Continuous r := by
    have : Continuous fun s : ℝ => inner d N 2 (W + s • ξ) :=
      continuous_finsetProd _ fun j _ => (cW d N j).continuous.comp (by fun_prop)
    fun_prop
  refine hessian_nonneg_of_cubic analytic_loss (r := r) hr.continuousAt fun s => ?_
  rw [h.loss_eq, h.loss_eq, h.inner_eq W, h.inner_eq (W + s • ξ)]
  have e2 : cH d N 0 (W + s • ξ) = s * cH d N 0 ξ := by rw [map_add, map_smul, h0, zero_add, smul_eq_mul]
  have e3 : cV d N 0 (W + s • ξ) = s * cV d N 0 ξ := by rw [map_add, map_smul, h1, zero_add, smul_eq_mul]
  have e4 : cW d N 1 (W + s • ξ) = s * cW d N 1 ξ := by rw [map_add, map_smul, h2, zero_add, smul_eq_mul]
  rw [e2, e3, e4, h0, h1, h2]
  have e5 : s * cV d N 0 ξ * (s * cW d N 1 ξ * inner d N 2 (W + s • ξ)) * (s * cH d N 0 ξ) - 1 =
      -(s ^ 3 * r s) - 1 := by simp only [r]; ring
  rw [e5]
  nlinarith [sq_nonneg (s ^ 3 * r s),
    sq_nonneg (s * cV d N 0 ξ * (s * cW d N 1 ξ * inner d N 2 (W + s • ξ)) * cH d N 1 (W + s • ξ)),
    sq_nonneg (cV d N 1 (W + s • ξ) * (s * cW d N 1 ξ * inner d N 2 (W + s • ξ)) * (s * cH d N 0 ξ)),
    sq_nonneg (cV d N 1 (W + s • ξ) * (s * cW d N 1 ξ * inner d N 2 (W + s • ξ)) * cH d N 1 (W + s • ξ))]

/-- On bounded subsets of the subspace the negative part of the Hessian is `O(|A 1|)`. -/
theorem hessian_lower_bound (R : ℝ) : ∃ C, ∀ W : Point (nPar d N), ‖W‖ ≤ R → cH d N 0 W = 0 → cV d N 0 W = 0 →
    ∀ ξ, -(C * |cW d N 1 W| * ‖ξ‖ ^ 2) ≤ ⟪fderiv ℝ (gradient (loss (dataX d) (dataY d N))) W ξ, ξ⟫ := by
  obtain ⟨e2, e3, -, e4⟩ := h.coord_e1
  set G := gradient (loss (dataX d) (dataY d N))
  have hG : AnalyticOnNhd ℝ (fderiv ℝ G) univ := (analytic_gradient analytic_loss).fderiv
  let R' := R + ‖cW d N 1‖ * R * ‖e1 d N‖
  have hK : IsCompact (Metric.closedBall (0 : Point (nPar d N)) (max R R')) := isCompact_closedBall _ _
  obtain ⟨L, hL⟩ : ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ G) (Metric.closedBall 0 (max R R')) := by
    have h1 : LocallyLipschitzOn (Metric.closedBall 0 (max R R')) (fderiv ℝ G) := by
      intro x _
      obtain ⟨L, t, ht, hL⟩ := ((hG x (mem_univ _)).contDiffAt (n := 1)).exists_lipschitzOnWith
      exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
    exact h1.exists_lipschitzOnWith_of_compact hK
  refine ⟨L * ‖e1 d N‖, fun W hW h0 h1 ξ => ?_⟩
  -- compare with the point where the entry `A 1` is replaced by zero
  let W' := W + (-cW d N 1 W) • e1 d N
  have h5 : 0 ≤ ⟪fderiv ℝ G W' ξ, ξ⟫ := by
    refine h.hessian_nonneg W' ?_ ?_ ?_ ξ
    · simp only [W', map_add, map_smul, h0, e2 0 (by norm_num), smul_zero, add_zero]
    · simp only [W', map_add, map_smul, h1, e3 0 (by norm_num), smul_zero, add_zero]
    · simp only [W', map_add, map_smul, e4, smul_eq_mul, mul_one, add_neg_cancel]
  have h6 : |cW d N 1 W| ≤ ‖cW d N 1‖ * R :=
    ((cW d N 1).le_opNorm W).trans (mul_le_mul_of_nonneg_left hW (norm_nonneg _))
  have h7 : ‖W - W'‖ = |cW d N 1 W| * ‖e1 d N‖ := by
    simp only [W', sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
  have h8 : ‖W'‖ ≤ R' := by
    have : ‖W'‖ ≤ ‖W‖ + ‖(-cW d N 1 W) • e1 d N‖ := norm_add_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_neg] at this
    refine this.trans (add_le_add hW (mul_le_mul_of_nonneg_right h6 (norm_nonneg _)))
  have h9 := hL.norm_sub_le (x := W) (y := W') (by simpa using Or.inl hW) (by simpa using Or.inr h8)
  rw [h7] at h9
  have h10 : |⟪(fderiv ℝ G W - fderiv ℝ G W') ξ, ξ⟫| ≤ L * (|cW d N 1 W| * ‖e1 d N‖) * ‖ξ‖ * ‖ξ‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (((fderiv ℝ G W - fderiv ℝ G W').le_opNorm ξ).trans (mul_le_mul_of_nonneg_right h9 (norm_nonneg _)))
      (norm_nonneg _))
  have h11 : ⟪(fderiv ℝ G W - fderiv ℝ G W') ξ, ξ⟫ = ⟪fderiv ℝ G W ξ, ξ⟫ - ⟪fderiv ℝ G W' ξ, ξ⟫ := by
    rw [_root_.sub_apply, inner_sub_left]
  rw [h11] at h10
  have h12 := (abs_le.1 h10).1
  nlinarith

/-! ### The dynamics on the subspace -/

omit h in
theorem coord_deriv {x : ℝ → Point (nPar d N)} {F : Point (nPar d N) → ℝ} (hx : IsFlowLine F univ x)
    (f : Point (nPar d N) →L[ℝ] ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => f (x t)) (-f (gradient F (x t))) (Ici 0) t :=
  (f.hasFDerivAt.comp_hasDerivWithinAt t (hx.deriv t ht)).congr_deriv (map_neg _ _)

/-- The differences of the squares of the coordinates are constant. -/
theorem conserved {x : ℝ → Point (nPar d N)} (hx : IsFlowLine (loss (dataX d) (dataY d N)) univ x)
    (h0 : cH d N 0 (x 0) = 0 ∧ cV d N 0 (x 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    cH d N 1 (x t) ^ 2 - cW d N 1 (x t) ^ 2 = cH d N 1 (x 0) ^ 2 - cW d N 1 (x 0) ^ 2 ∧
    cV d N 1 (x t) ^ 2 - cW d N 1 (x t) ^ 2 = cV d N 1 (x 0) ^ 2 - cW d N 1 (x 0) ^ 2 ∧
    ∀ j, 0 < j → j < N - 1 →
      cW d N j (x t) ^ 2 - cW d N 1 (x t) ^ 2 = cW d N j (x 0) ^ 2 - cW d N 1 (x 0) ^ 2 := by
  have h3 := h.three
  obtain ⟨e1, e2⟩ := h.subspace_invariant hx h0 ht
  obtain ⟨a1, a2, a3⟩ := h.ip_fac (x t)
  obtain ⟨b1, b2, b3⟩ := h.ip_fac (x 0)
  rw [e1] at a1; rw [e2] at a3; rw [h0.1] at b1; rw [h0.2] at b3
  have c1 := ip_const hx (i := 1) (by omega) ht
  have c2 := ip_const hx (i := N - 1) (by omega) ht
  rw [a1, b1, a2 1 one_pos (by omega), b2 1 one_pos (by omega)] at c1
  rw [a1, b1, a3, b3] at c2
  refine ⟨by linarith, by linarith, fun j hj hjN => ?_⟩
  have c3 := ip_const hx (i := j) (by omega) ht
  rw [a1, b1, a2 j hj hjN, b2 j hj hjN] at c3
  linarith

end Narrow

/-- The open set in the proof of Proposition 9.4(b). -/
def openB (d : ℕ → ℕ) (N : ℕ) : Set (Point (nPar d N)) :=
  ({W | 0 < cW d N 1 W} ∩ {W | cW d N 1 W < cH d N 1 W} ∩ {W | cW d N 1 W < cV d N 1 W}) ∩
    ⋂ j ∈ Finset.Ico 2 (N - 1), {W | cW d N 1 W < cW d N j W}

theorem isOpen_openB : IsOpen (openB d N) :=
  (((isOpen_lt continuous_const (cW d N 1).continuous).inter
    (isOpen_lt (cW d N 1).continuous (cH d N 1).continuous)).inter
    (isOpen_lt (cW d N 1).continuous (cV d N 1).continuous)).inter
    (isOpen_biInter_finset fun j _ => isOpen_lt (cW d N 1).continuous (cW d N j).continuous)

/-- The linear forms `H` and `V`. -/
def formB (d : ℕ → ℕ) (N : ℕ) : Point (nPar d N) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i => if i = 0 then cH d N 0 else cV d N 0

theorem formB_eq_zero {W : Point (nPar d N)} : formB d N W = 0 ↔ cH d N 0 W = 0 ∧ cV d N 0 W = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [formB] using congrFun h 0, by simpa [formB] using congrFun h 1⟩
  · rintro ⟨h1, h2⟩
    funext i
    fin_cases i
    · simpa [formB] using h1
    · simpa [formB] using h2

namespace Narrow
variable (h : Narrow d N)
include h

/-- The entry `A 1` tends to zero exponentially. -/
theorem decay {x : ℝ → Point (nPar d N)} (hx : IsFlowLine (loss (dataX d) (dataY d N)) univ x)
    (hU : x 0 ∈ openB d N) (h0 : cH d N 0 (x 0) = 0 ∧ cV d N 0 (x 0) = 0) :
    ∃ c > 0, ∀ t, 0 ≤ t → |cW d N 1 (x t)| ≤ |cW d N 1 (x 0)| * Real.exp (-(c * t)) := by
  have h3 := h.three
  obtain ⟨⟨⟨hw, hH⟩, hV⟩, hj⟩ := hU
  simp only [mem_iInter, mem_ofPred_eq] at hw hH hV hj
  let a : ℕ → ℝ := fun j => cW d N j (x 0) ^ 2 - cW d N 1 (x 0) ^ 2
  have ha : ∀ j ∈ Finset.Ico 2 (N - 1), 0 < a j := fun j hj' => by
    have := hj j hj'; simp only [a]; nlinarith
  have hA : 0 < cH d N 1 (x 0) ^ 2 - cW d N 1 (x 0) ^ 2 := by nlinarith
  have hB : 0 < cV d N 1 (x 0) ^ 2 - cW d N 1 (x 0) ^ 2 := by nlinarith
  let c := (cV d N 1 (x 0) ^ 2 - cW d N 1 (x 0) ^ 2) * (∏ j ∈ Finset.Ico 2 (N - 1), a j) *
    (cH d N 1 (x 0) ^ 2 - cW d N 1 (x 0) ^ 2)
  have hprod : 0 < ∏ j ∈ Finset.Ico 2 (N - 1), a j := Finset.prod_pos ha
  have hc : 0 < c := mul_pos (mul_pos hB hprod) hA
  let P : ℝ → ℝ := fun t => (cV d N 1 (x t) * inner d N 2 (x t) * cH d N 1 (x t)) ^ 2
  have hP : ∀ t, 0 ≤ t → c ≤ P t := by
    intro t ht
    obtain ⟨c1, c2, c3⟩ := h.conserved hx h0 ht
    have e1 : ∏ j ∈ Finset.Ico 2 (N - 1), a j ≤ inner d N 2 (x t) ^ 2 := by
      rw [inner, ← Finset.prod_pow]
      refine Finset.prod_le_prod₀ (fun j hj' => (ha j hj').le) fun j hj' => ?_
      have hj'' := Finset.mem_Ico.1 hj'
      have := c3 j (by omega) hj''.2
      simp only [a]; nlinarith [sq_nonneg (cW d N 1 (x t))]
    have e2 : cV d N 1 (x 0) ^ 2 - cW d N 1 (x 0) ^ 2 ≤ cV d N 1 (x t) ^ 2 := by
      nlinarith [sq_nonneg (cW d N 1 (x t))]
    have e3 : cH d N 1 (x 0) ^ 2 - cW d N 1 (x 0) ^ 2 ≤ cH d N 1 (x t) ^ 2 := by
      nlinarith [sq_nonneg (cW d N 1 (x t))]
    simp only [P, mul_pow]
    exact mul_le_mul (mul_le_mul e2 e1 hprod.le (sq_nonneg _)) e3 hA.le
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  -- `w² exp(2 c t)` does not increase
  let g : ℝ → ℝ := fun t => cW d N 1 (x t) ^ 2 * Real.exp (2 * c * t)
  have hg : ∀ t, 0 ≤ t → HasDerivWithinAt g
      (2 * cW d N 1 (x t) ^ 2 * (c - P t) * Real.exp (2 * c * t)) (Ici 0) t := by
    intro t ht
    obtain ⟨e1, e2⟩ := h.subspace_invariant hx h0 ht
    have d1 := coord_deriv hx (cW d N 1) ht
    rw [h.gradient_e1 _ e1 e2] at d1
    have d2 : HasDerivAt (fun t => Real.exp (2 * c * t)) (Real.exp (2 * c * t) * (2 * c * 1)) t :=
      ((hasDerivAt_id t).const_mul (2 * c)).exp
    refine ((d1.pow 2).mul d2.hasDerivWithinAt).congr_deriv ?_
    simp only [P]; norm_num; ring
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs => (hg s hs).continuousWithinAt)
      (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Ici] at hs
      exact ((hg s hs.le).hasDerivAt (Ici_mem_nhds hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hs
      rw [((hg s hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv]
      have := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg (cW d N 1 (x s))))
        (sub_nonneg.2 (hP s hs.le))) (Real.exp_pos (2 * c * s)).le
      nlinarith
  refine ⟨c, hc, fun t ht => ?_⟩
  have h4 := hanti (mem_Ici.2 le_rfl) ht ht
  simp only [g, mul_zero, Real.exp_zero, mul_one] at h4
  have h5 : Real.exp (2 * c * t) = Real.exp (c * t) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [h5, ← mul_pow] at h4
  have h6 := sq_le_sq.1 h4
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at h6
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h6

/-- The largest eigenvalue of `-(1+t) D²F` tends to zero. -/
theorem topEig_tendsto {x : ℝ → Point (nPar d N)} (hx : IsNonglobal (dataX d) (dataY d N) x)
    (hU : x 0 ∈ openB d N) (h0 : cH d N 0 (x 0) = 0 ∧ cV d N 0 (x 0) = 0) :
    Tendsto (topEig (loss (dataX d) (dataY d N)) x) atTop (𝓝 0) := by
  have h3 := h.three
  obtain ⟨hflow, Ws, hlim, -⟩ := id hx
  obtain ⟨c, hc, hdecay⟩ := h.decay hflow hU h0
  obtain ⟨C, hC⟩ := h.hessian_lower_bound (‖Ws‖ + 1)
  have hn := nPar_pos (by omega : 1 ≤ N) h.pos
  -- the upper bound
  have h1 : ∀ᶠ t in atTop, topEig (loss (dataX d) (dataY d N)) x t ≤
      |C| * |cW d N 1 (x 0)| * ((1 + t) * Real.exp (-(c * t))) := by
    have h2 : ∀ᶠ t in atTop, ‖x t‖ < ‖Ws‖ + 1 := hlim.norm.eventually_lt_const (by linarith)
    filter_upwards [h2, eventually_ge_atTop 0] with t h4 h5
    obtain ⟨e1, e2⟩ := h.subspace_invariant hflow h0 h5
    refine (topEig_le hn analytic_loss h5 (hC (x t) h4.le e1 e2)).trans ?_
    have h6 : C * |cW d N 1 (x t)| ≤ |C| * (|cW d N 1 (x 0)| * Real.exp (-(c * t))) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hdecay t h5) (abs_nonneg C))
    calc (1 + t) * (C * |cW d N 1 (x t)|) ≤ (1 + t) * (|C| * (|cW d N 1 (x 0)| * Real.exp (-(c * t)))) :=
          mul_le_mul_of_nonneg_left h6 (by linarith)
      _ = _ := by ring
  have h2 : Tendsto (fun t => |C| * |cW d N 1 (x 0)| * ((1 + t) * Real.exp (-(c * t)))) atTop (𝓝 0) := by
    have e1 : Tendsto (fun t : ℝ => c * t) atTop atTop := tendsto_id.const_mul_atTop hc
    have e2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp e1
    have e3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp e1
    have e4 := (e2.add (e3.const_mul (1 / c))).const_mul (|C| * |cW d N 1 (x 0)|)
    simp only [mul_zero, add_zero] at e4
    refine e4.congr fun t => ?_
    simp only [Function.comp, pow_zero, pow_one]
    field_simp
  -- the limit exists and is not negative
  obtain ⟨-, -, h4, -⟩ := theoremA (by omega : 2 ≤ N) h.pos (dataX d) (dataY d N)
  obtain ⟨l, hl0, hl⟩ := h4 x hx
  have h5 : l ≤ 0 := by
    have e1 : Tendsto (fun t => ((|C| * |cW d N 1 (x 0)| * ((1 + t) * Real.exp (-(c * t))) : ℝ) : EReal)) atTop
        (𝓝 ((0 : ℝ) : EReal)) := EReal.tendsto_coe.2 h2
    refine le_of_tendsto_of_tendsto hl (by simpa using e1) ?_
    filter_upwards [h1] with t ht using EReal.coe_le_coe_iff.2 ht
  have h6 : l = ((0 : ℝ) : EReal) := by rw [EReal.coe_zero]; exact le_antisymm h5 hl0
  rw [h6] at hl
  exact EReal.tendsto_coe.1 hl

/-- A point where the loss is zero. -/
theorem loss_zero : loss (dataX d) (dataY d N) (ofEnt d N fun _ a b => if a = 0 ∧ b = 0 then 1 else 0) = 0 := by
  have h3 := h.three
  have p := h.pos
  have e1 : ∀ b < 2, cH d N b (ofEnt d N fun _ a b => if a = 0 ∧ b = 0 then 1 else 0) = if b = 0 then 1 else 0 :=
    fun b hb => by rw [cH, ent_ofEnt _ (by omega) (p _ (by omega)) (by rw [h.first]; exact hb)]; simp
  have e2 : ∀ a < 2, cV d N a (ofEnt d N fun _ a b => if a = 0 ∧ b = 0 then 1 else 0) = if a = 0 then 1 else 0 :=
    fun a ha => by
      rw [cV, ent_ofEnt _ (by omega) (by rw [show N - 1 + 1 = N by omega, h.last]; exact ha) (p _ (by omega))]; simp
  have e3 : inner d N 1 (ofEnt d N fun _ a b => if a = 0 ∧ b = 0 then 1 else 0) = 1 :=
    Finset.prod_eq_one fun j hj => by
      have := Finset.mem_Ico.1 hj
      rw [cW, ent_ofEnt _ (by omega) (p _ (by omega)) (p _ (by omega))]; simp
  rw [h.loss_eq, e1 0 (by norm_num), e1 1 (by norm_num), e2 0 (by norm_num), e2 1 (by norm_num), e3]
  norm_num

/-- The starts in the relatively open set converge to points that are not global minimizers, the
largest eigenvalue tends to zero, and the trajectories are not stationary. -/
theorem subset_flatSet : openB d N ∩ {W | formB d N W = 0} ⊆
    flatSet (dataX d) (dataY d N) ∩ {W | gradient (loss (dataX d) (dataY d N)) W ≠ 0} := by
  have h3 := h.three
  rintro W₀ ⟨hU, hE⟩
  have hE' := formB_eq_zero.1 hE
  obtain ⟨x, hx, hx0, -, Ws, hlim, -⟩ :=
    flow_exists_and_converges (by omega : 2 ≤ N) (dataX d) (dataY d N) W₀
  have hinv : ∀ t, 0 ≤ t → cH d N 0 (x t) = 0 ∧ cV d N 0 (x t) = 0 := fun t ht =>
    h.subspace_invariant hx (by rw [hx0]; exact hE') ht
  have hnon : IsNonglobal (dataX d) (dataY d N) x := by
    refine ⟨hx, Ws, hlim, fun hmin => ?_⟩
    have h1 : cH d N 0 Ws = 0 := mem_of_limit hlim (K := {W | cH d N 0 W = 0})
      (isClosed_eq (cH d N 0).continuous continuous_const) fun t ht => (hinv t ht).1
    have h2 : cV d N 0 Ws = 0 := mem_of_limit hlim (K := {W | cV d N 0 W = 0})
      (isClosed_eq (cV d N 0).continuous continuous_const) fun t ht => (hinv t ht).2
    have h4 := hmin (ofEnt d N fun _ a b => if a = 0 ∧ b = 0 then 1 else 0)
    rw [h.loss_zero, h.loss_eq, h1, h2] at h4
    nlinarith [sq_nonneg (cV d N 1 Ws * inner d N 1 Ws * cH d N 1 Ws)]
  refine ⟨⟨x, ⟨hnon, h.topEig_tendsto hnon (by rw [hx0]; exact hU) (hinv 0 le_rfl)⟩, hx0⟩, fun hzero => ?_⟩
  -- the derivative of the entry `A 1` is not zero
  have h1 := h.gradient_e1 W₀ hE'.1 hE'.2
  rw [hzero, map_zero] at h1
  obtain ⟨⟨⟨hw, hH⟩, hV⟩, hj⟩ := hU
  simp only [mem_iInter, mem_ofPred_eq] at hw hH hV hj
  have h2 : 0 < inner d N 2 W₀ := Finset.prod_pos fun j hj' => hw.trans (hj j hj')
  have h4 : 0 < cW d N 1 W₀ * (cV d N 1 W₀ * inner d N 2 W₀ * cH d N 1 W₀) ^ 2 :=
    mul_pos hw (pow_pos (mul_pos (mul_pos (hw.trans hV) h2) (hw.trans hH)) 2)
  exact h4.ne h1

theorem openB_nonempty : ∃ W ∈ openB d N, formB d N W = 0 := by
  have h3 := h.three
  have p := h.pos
  let f : ℕ → ℕ → ℕ → ℝ := fun i a b =>
    if i = 1 then 1 else if (i = 0 ∧ b = 0) ∨ (i = N - 1 ∧ a = 0) then 0 else 2
  have e1 : cW d N 1 (ofEnt d N f) = 1 := by
    rw [cW, ent_ofEnt _ (by omega) (p _ (by omega)) (p _ (by omega))]; simp [f]
  have e2 : cH d N 1 (ofEnt d N f) = 2 := by
    rw [cH, ent_ofEnt _ (by omega) (p _ (by omega)) (by rw [h.first]; omega)]
    simp only [f]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have e3 : cV d N 1 (ofEnt d N f) = 2 := by
    rw [cV, ent_ofEnt _ (by omega) (by rw [show N - 1 + 1 = N by omega, h.last]; omega) (p _ (by omega))]
    simp only [f]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨ofEnt d N f, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · show 0 < cW d N 1 _
    rw [e1]; norm_num
  · show cW d N 1 _ < cH d N 1 _
    rw [e1, e2]; norm_num
  · show cW d N 1 _ < cV d N 1 _
    rw [e1, e3]; norm_num
  · simp only [mem_iInter]
    intro j hj
    have hj' := Finset.mem_Ico.1 hj
    show cW d N 1 _ < cW d N j _
    rw [e1, cW, ent_ofEnt _ (by omega) (p _ (by omega)) (p _ (by omega))]
    simp only [f]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
  · rw [formB_eq_zero]
    constructor
    · rw [cH, ent_ofEnt _ (by omega) (p _ (by omega)) (p _ (by omega))]; simp [f]
    · rw [cV, ent_ofEnt _ (by omega) (p _ (by omega)) (p _ (by omega))]
      simp only [f]
      rw [ite_eq_right (by omega), ite_eq_left (by simp)]

theorem formB_surjective : Function.Surjective (formB d N) := by
  have h3 := h.three
  have p := h.pos
  intro c
  refine ⟨ofEnt d N fun i a b => if i = 0 ∧ b = 0 then c 0 else if i = N - 1 ∧ a = 0 then c 1 else 0, ?_⟩
  funext i
  fin_cases i
  · show cH d N 0 _ = c 0
    rw [cH, ent_ofEnt _ (by omega) (p _ (by omega)) (p _ (by omega))]; simp
  · show cV d N 0 _ = c 1
    rw [cV, ent_ofEnt _ (by omega) (p _ (by omega)) (p _ (by omega)), ite_eq_right (by omega),
      ite_eq_left ⟨rfl, rfl⟩]

end Narrow

/-- **Proposition 9.4(b).** For the widths `2, 1, …, 1, 2` with `N ≥ 3`, `X = 1` and `Y = diag(1, 0)`, the
initial tuples whose limit is not a global minimizer and for which `λ → 0` contain a nonempty relatively
open subset of a linear subspace of codimension `2`. The trajectories are not stationary. -/
theorem sharp_second (h : Narrow d N) :
    ∃ (L : Point (nPar d N) →L[ℝ] (Fin 2 → ℝ)) (U : Set (Point (nPar d N))),
      Function.Surjective L ∧ IsOpen U ∧ (∃ W ∈ U, L W = 0) ∧
        U ∩ {W | L W = 0} ⊆ flatSet (dataX d) (dataY d N) ∩ {W | gradient (loss (dataX d) (dataY d N)) W ≠ 0} :=
  ⟨formB d N, openB d N, h.formB_surjective, isOpen_openB, h.openB_nonempty, h.subset_flatSet⟩

/-- **The bound `n - 2` in Theorem A is attained**, for every depth `N ≥ 3`. -/
theorem flatSet_dim_eq (h : Narrow d N) :
    dimH (flatSet (dataX d) (dataY d N)) = ((nPar d N - 2 : ℕ) : ℝ≥0∞) ∧
      dimP (flatSet (dataX d) (dataY d N)) = ((nPar d N - 2 : ℕ) : ℝ≥0∞) := by
  have h3 := h.three
  obtain ⟨-, -, -, hP, hH⟩ := theoremA (by omega : 2 ≤ N) h.pos (dataX d) (dataY d N)
  have h1 := (dimH_relOpen (formB d N) h.formB_surjective isOpen_openB h.openB_nonempty).symm.le.trans
    (dimH_mono (h.subset_flatSet.trans inter_subset_left))
  exact ⟨le_antisymm hH h1, le_antisymm hP (h1.trans (dimH_le_dimP _))⟩


end LinearFlow
