module

public import LinearFlow.Chart.Normal

/-!
# Lemma 8.1 for the network without data matrix, as a submersion

The functions `φ` and `Z` near the critical point. They are independent, and they are completed to a chart in
`Chart/Lemma81.lean`.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient

noncomputable section
namespace LinearFlow

variable {d b : ℕ → ℕ} {L r : ℕ} {U : Matrix (Fin (d (L + 1))) (Fin r ⊕ Fin (b (L + 1))) ℝ}
  {V : Matrix (Fin (d 0)) (Fin r ⊕ Fin (b 0)) ℝ} {σ : Fin r → ℝ} {s : ℕ → ℝ}
  {E : ∀ i, Matrix (Fin (d i)) (Fin (b i)) ℝ} {D : ∀ i, Matrix (Fin (b i)) (Fin (d i)) ℝ}

/-- The angles that rotate a parameter vector near the critical point into the slice. -/
theorem exists_angles (hU : U * Uᵀ = 1) (hV : V * Vᵀ = 1) (hσ : ∀ i, 0 < σ i) {Wc : Point (nPar d (L + 1))}
    (hc : tb U V Wc = blk₀ (b (L + 1)) (b 0) σ) :
    ∃ τ : Point (nPar d (L + 1)) → (Fin r × Fin (b 0) → ℝ), AnalyticAt ℝ τ Wc ∧
      rho U V σ s (Wc, τ Wc) = Wc ∧ (∀ᶠ W in 𝓝 Wc, slc U V σ s (W, τ W) = 0) ∧
      AnalyticAt ℝ (fun W => rho U V σ s (W, τ W)) Wc ∧
      ∀ w, fderiv ℝ (slc U V σ s) (Wc, 0) (w, 0) = 0 → fderiv ℝ (fun W => rho U V σ s (W, τ W)) Wc w = w := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := exists_implicit (analyticAt_slc (U := U) (V := V) (σ := σ) (s := s) (Wc, 0))
    (slc_zero hc) (slc_injective hσ hc)
  have hpair : AnalyticAt ℝ (fun W => (W, τ W)) Wc := analyticAt_id.prod h1
  have hr : AnalyticAt ℝ (rho U V σ s) (Wc, τ Wc) := analyticAt_rho _
  refine ⟨τ, h1, by rw [h2]; exact rho_zero hU hV Wc, h3, AnalyticAt.comp (g := rho U V σ s) hr hpair, fun w hw => ?_⟩
  have e1 : HasFDerivAt (fun W => rho U V σ s (W, τ W))
      ((fderiv ℝ (rho U V σ s) (Wc, τ Wc)).comp ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ τ Wc))) Wc :=
    HasFDerivAt.comp (g := rho U V σ s) (f := fun W => (W, τ W)) Wc hr.differentiableAt.hasFDerivAt
      ((hasFDerivAt_id Wc).prodMk h1.differentiableAt.hasFDerivAt)
  rw [e1.fderiv]
  show fderiv ℝ (rho U V σ s) (Wc, τ Wc) (w, fderiv ℝ τ Wc w) = w
  rw [h4 w hw, h2]
  refine fderiv_line (analyticAt_rho _).differentiableAt ?_
  have e2 : (fun t : ℝ => rho U V σ s ((Wc, 0) + t • (w, (0 : Fin r × Fin (b 0) → ℝ)))) = fun t => Wc + t • w := by
    funext t
    rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, rho_zero hU hV]
  rw [e2]
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add Wc

/-- The form with analytic coefficients. -/
theorem analyticAt_bf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {bo bi : ℕ} {x : F}
    {R : F → Matrix (Fin r) (Fin r) ℝ} {Q : F → Matrix (Fin bo) (Fin bi) ℝ} {B : F → Matrix (Fin r) (Fin bi) ℝ}
    (hR : AMat R x) (hQ : AMat Q x) (hB : AMat B x) (A A' : BM r bo bi) :
    AnalyticAt ℝ (fun z => bf (R z) (Q z) (B z) A A') x := by
  have h1 := ((AMat.const (x := x) A.toBlocks₂₁).mul hR).mul (AMat.const A'.toBlocks₁₂)
  have h2 := ((AMat.const (x := x) A'.toBlocks₂₁).mul hR).mul (AMat.const A.toBlocks₁₂)
  have h3 := ((AMat.const (x := x) A.toBlocks₂₁).mul hR).mul hB
  have h4 := ((AMat.const (x := x) A'.toBlocks₂₁).mul hR).mul hB
  exact ((analyticAt_const.add (h1.ip hQ)).add (h2.ip hQ)).add (h3.ip h4)

/-- **Lemma 8.1** for the network without data matrix: the functions `φ` and `Z`. -/
theorem exists_normal_form (hL : 1 ≤ L) (hd : ∀ i ≤ L + 1, d i = r + b i) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1) (hσ : ∀ i, 0 < σ i) (hs : ∀ j, 0 ≤ s j)
    (hsσ : ∀ i j, j < b 0 → j < b (L + 1) → s j ≤ σ i) {Wc : Point (nPar d (L + 1))}
    (hcrit : seg (fac Wc) 0 (L + 1) = U * blk₀ (b (L + 1)) (b 0) σ * Vᵀ) :
    ∃ (m : ℕ) (φ : Point (nPar d (L + 1)) → Point m) (Z : Point (nPar d (L + 1)) → Point (nPar b (L + 1))),
      AnalyticAt ℝ φ Wc ∧ AnalyticAt ℝ Z Wc ∧ Function.Surjective (fderiv ℝ (fun W => (φ W, Z W)) Wc) ∧
      φ Wc = 0 ∧ seg (fac (Z Wc)) 0 (L + 1) = 0 ∧
      (∀ᶠ W in 𝓝 Wc, loss (N := L + 1) 1 (U * blk (b (L + 1)) (b 0) σ s * Vᵀ) W =
        1 / 2 * ‖φ W‖ ^ 2 + loss (N := L + 1) 1 (rdiag (b (L + 1)) (b 0) s) (Z W)) ∧
      ∀ᶠ W in 𝓝 Wc, φ W = 0 → (seg (fac W) 0 (L + 1)).rank = r → seg (fac (Z W)) 0 (L + 1) = 0 := by
  have hc : tb U V Wc = blk₀ (b (L + 1)) (b 0) σ := by
    rw [tb, hcrit]
    calc Uᵀ * (U * blk₀ (b (L + 1)) (b 0) σ * Vᵀ) * V = (Uᵀ * U) * blk₀ (b (L + 1)) (b 0) σ * (Vᵀ * V) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  have h11 : (tb U V Wc).toBlocks₁₁ = Matrix.diagonal σ := by rw [hc]; rfl
  have hfit : (tb U V Wc).toBlocks₁₁.det ≠ 0 := by
    rw [h11, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => (hσ i).ne'
  obtain ⟨E, D, hE0, hEN, hDN, hg⟩ := exists_ED hU hV hd hfit
  have hG : ChartGood U V E D Wc := ⟨hfit, fun i hi => by rw [hg i hi, Matrix.det_one]; exact one_ne_zero⟩
  obtain ⟨m, β, ℓ, hβ, hℓ, hℓ'⟩ := exists_coords (slice (b (L + 1)) (b 0) σ s)
  obtain ⟨τ, -, hτc, hτ, hWa, hWd⟩ := exists_angles (s := s) hU' hV' hσ hc
  set W' : Point (nPar d (L + 1)) → Point (nPar d (L + 1)) := fun W => rho U V σ s (W, τ W) with hW'
  have hW'c : W' Wc = Wc := hτc
  let y : Point (nPar d (L + 1)) → Fin m → ℝ := fun W => yfit U V σ ℓ (W' W)
  let Z : Point (nPar d (L + 1)) → Point (nPar b (L + 1)) := fun W => zmap U V E D (W' W)
  have hya : AnalyticAt ℝ y Wc :=
    AnalyticAt.comp (g := yfit U V σ ℓ) (by rw [hW'c]; exact analyticAt_yfit ℓ Wc) hWa
  have hZa : AnalyticAt ℝ Z Wc :=
    AnalyticAt.comp (g := zmap U V E D) (by rw [hW'c]; exact analyticAt_zmap hG) hWa
  -- the values at the critical point
  have hyc : y Wc = 0 := by
    show ℓ (cut r (b (L + 1)) (b 0) (tb U V (W' Wc) - blk₀ (b (L + 1)) (b 0) σ)) = 0
    rw [hW'c, hc, sub_self, map_zero, map_zero]
  have hZc : seg (fac (Z Wc)) 0 (L + 1) = 0 := by
    have h1 := seg_zmap hU hV hd hE0 hEN hDN hG
    have e1 : (tb U V Wc).toBlocks₂₂ = 0 := by rw [hc]; rfl
    have e2 : (tb U V Wc).toBlocks₂₁ = 0 := by rw [hc]; rfl
    rw [e1, e2, Matrix.zero_mul, Matrix.zero_mul, zero_add] at h1
    show seg (fac (zmap U V E D (W' Wc))) 0 (L + 1) = 0
    rw [hW'c]; exact h1.symm
  -- the coefficients of the quadratic form
  let R : Point (nPar d (L + 1)) → Matrix (Fin r) (Fin r) ℝ := fun W => (tb U V (W' W)).toBlocks₁₁⁻¹
  let Q : Point (nPar d (L + 1)) → Matrix (Fin (b (L + 1))) (Fin (b 0)) ℝ := fun W =>
    seg (fac (Z W)) 0 (L + 1) - rdiag (b (L + 1)) (b 0) s
  let B : Point (nPar d (L + 1)) → Matrix (Fin r) (Fin (b 0)) ℝ := fun W => (tb U V (W' W)).toBlocks₁₂
  have htba : AMat (fun W => tb U V (W' W)) Wc := AMat.comp (f := W') (amat_tb _) hWa
  have hRa : AMat R Wc := by
    refine AMat.inv (fun i j => htba (Sum.inl i) (Sum.inl j)) ?_
    show (tb U V (W' Wc)).toBlocks₁₁.det ≠ 0
    rw [hW'c]; exact hfit
  have hQa : AMat Q Wc := (AMat.comp (f := Z) (amat_seg 0 (L + 1) _) hZa).sub (AMat.const _)
  have hBa : AMat B Wc := fun i j => htba (Sum.inl i) (Sum.inr j)
  let M : Point (nPar d (L + 1)) → Matrix (Fin m) (Fin m) ℝ := fun W =>
    Matrix.of fun i j => bf (R W) (Q W) (B W) (β i) (β j)
  have hMqf : ∀ W v, qf (M W) v = bf (R W) (Q W) (B W) (∑ i, v i • β i) (∑ i, v i • β i) := fun W v => qf_bf _ _ _ β v
  have hMpos : ∀ v : Fin m → ℝ, v ≠ 0 → 0 < qf (M Wc) v := by
    intro v hv
    rw [hMqf]
    have e1 : R Wc = (Matrix.diagonal σ)⁻¹ := by
      show (tb U V (W' Wc)).toBlocks₁₁⁻¹ = _
      rw [hW'c, h11]
    have e2 : Q Wc = 0 - rdiag (b (L + 1)) (b 0) s := by
      show seg (fac (Z Wc)) 0 (L + 1) - _ = _
      rw [hZc]
    have e3 : B Wc = 0 := by
      show (tb U V (W' Wc)).toBlocks₁₂ = 0
      rw [hW'c, hc]; rfl
    rw [e1, e2, e3]
    refine bf_pos hσ hs hsσ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hβ i)) fun h0 => hv ?_
    rw [← hℓ' v, h0, map_zero]
  obtain ⟨N, hNa, hN⟩ := exists_cholesky m M (fun i j => analyticAt_bf hRa hQa hBa _ _)
    (Eventually.of_forall fun W i j => bf_symm _ _ _ _ _) hMpos
  have hNdet : (N Wc).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := hN.self_of_nhds v
    have h2 : ∑ i, (∑ j, N Wc i j * v j) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by
      have : ∑ j, N Wc i j * v j = 0 := congrFun hv0 i
      rw [this]; norm_num
    have h3 := hMpos v hv
    rw [← h1, h2] at h3
    exact lt_irrefl _ h3
  let φ : Point (nPar d (L + 1)) → Point m := fun W => toLp 2 fun i => ∑ j, N W i j * y W j
  have hyj : ∀ j, AnalyticAt ℝ (fun W => y W j) Wc := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).analyticAt _ |>.comp hya
  have hφa : AnalyticAt ℝ φ Wc := by
    have h1 : AnalyticAt ℝ (fun W i => ∑ j, N W i j * y W j) Wc :=
      AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun j _ => (hNa i j).mul (hyj j)
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin m => ℝ).symm : (Fin m → ℝ) →L[ℝ] Point m).analyticAt _ |>.comp h1
  have hφnorm : ∀ W, ‖φ W‖ ^ 2 = ∑ i, (∑ j, N W i j * y W j) ^ 2 := fun W => by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have hGe : ∀ᶠ W in 𝓝 Wc, ChartGood U V E D (W' W) := by
    have h1 : Tendsto W' (𝓝 Wc) (𝓝 Wc) := by
      have := hWa.continuousAt.tendsto
      rwa [hW'c] at this
    exact h1.eventually hG.eventually
  -- the fitted coordinates recover the fitted blocks
  have hrec : ∀ W, slc U V σ s (W, τ W) = 0 →
      ∑ i, y W i • β i = cut r (b (L + 1)) (b 0) (tb U V (W' W) - blk₀ (b (L + 1)) (b 0) σ) := fun W hW =>
    hℓ _ (cut_mem_slice hL hU hV hW)
  refine ⟨m, φ, Z, hφa, hZa, ?_, ?_, hZc, ?_, ?_⟩
  · -- surjectivity of the derivative
    rintro ⟨v, ζ⟩
    let v' : Fin m → ℝ := (N Wc)⁻¹ *ᵥ v.ofLp
    have hv' : ∀ i, ∑ j, N Wc i j * v' j = v i := fun i => by
      have h1 : N Wc *ᵥ v' = v.ofLp := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hNdet), Matrix.one_mulVec]
      exact congrFun h1 i
    obtain ⟨w, hw1, hw2, hw3⟩ := exists_direction (E := E) (D := D) hL hU hV hσ hc hfit hg ℓ
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (v' i) (hβ i)) ζ
    rw [hℓ'] at hw2
    have hWw := hWd w hw1
    have hyd : fderiv ℝ y Wc w = v' := by
      have h1 : HasFDerivAt y ((fderiv ℝ (yfit U V σ ℓ) (W' Wc)).comp (fderiv ℝ W' Wc)) Wc :=
        (analyticAt_yfit ℓ (W' Wc)).differentiableAt.hasFDerivAt.comp Wc hWa.differentiableAt.hasFDerivAt
      rw [h1.fderiv]
      show fderiv ℝ (yfit U V σ ℓ) (W' Wc) (fderiv ℝ W' Wc w) = v'
      rw [hWw, hW'c]; exact hw2
    have hZd : fderiv ℝ Z Wc w = ζ := by
      have h1 : HasFDerivAt Z ((fderiv ℝ (zmap U V E D) (W' Wc)).comp (fderiv ℝ W' Wc)) Wc := by
        have h2 : HasFDerivAt (zmap U V E D) (fderiv ℝ (zmap U V E D) (W' Wc)) (W' Wc) := by
          rw [hW'c]; exact (analyticAt_zmap hG).differentiableAt.hasFDerivAt
        exact HasFDerivAt.comp (g := zmap U V E D) (f := W') Wc h2 hWa.differentiableAt.hasFDerivAt
      rw [h1.fderiv]
      show fderiv ℝ (zmap U V E D) (W' Wc) (fderiv ℝ W' Wc w) = ζ
      rw [hWw, hW'c]; exact hw3
    have hφd : fderiv ℝ φ Wc w = v := by
      refine fderiv_line hφa.differentiableAt ?_
      have hl : HasDerivAt (fun t : ℝ => Wc + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add Wc
      have h0 : Wc + (0:ℝ) • w = Wc := by simp
      have h1 : ∀ i j, HasDerivAt (fun t : ℝ => N (Wc + t • w) i j) (fderiv ℝ (fun W => N W i j) Wc w) 0 := fun i j => by
        have h2 : HasFDerivAt (fun W => N W i j) (fderiv ℝ (fun W => N W i j) Wc) (Wc + (0:ℝ) • w) := by
          rw [h0]; exact (hNa i j).differentiableAt.hasFDerivAt
        exact h2.comp_hasDerivAt (0:ℝ) hl
      have h3 : ∀ j, HasDerivAt (fun t : ℝ => y (Wc + t • w) j) (v' j) 0 := fun j => by
        have h2 : HasFDerivAt y (fderiv ℝ y Wc) (Wc + (0:ℝ) • w) := by
          rw [h0]; exact hya.differentiableAt.hasFDerivAt
        have h4 := h2.comp_hasDerivAt (0:ℝ) hl
        rw [hyd] at h4
        exact (hasDerivAt_pi.1 h4) j
      have h5 : HasDerivAt (fun (t : ℝ) i => ∑ j, N (Wc + t • w) i j * y (Wc + t • w) j) v.ofLp 0 := by
        refine hasDerivAt_pi.2 fun i => ?_
        refine (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (h1 i j).mul (h3 j)).congr_deriv ?_
        rw [← hv' i]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h0, hyc, Pi.zero_apply, mul_zero, zero_add]
      exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin m => ℝ).symm :
        (Fin m → ℝ) →L[ℝ] Point m).hasFDerivAt.comp_hasDerivAt (0:ℝ) h5
    refine ⟨w, ?_⟩
    rw [(hφa.differentiableAt.hasFDerivAt.prodMk hZa.differentiableAt.hasFDerivAt).fderiv]
    exact Prod.ext hφd hZd
  · ext i
    show ∑ j, N Wc i j * y Wc j = 0
    rw [hyc]; simp
  · -- the loss
    filter_upwards [hτ, hGe, hN] with W h1 h2 h3
    have h4 := loss_normal (s := s) hL hU hU' hV hV' hd hE0 hEN hDN (z := (W, τ W)) h2
    rw [hφnorm, h3, hMqf, hrec W h1]
    exact h4
  · -- critical points of the same rank
    have hNe : ∀ᶠ W in 𝓝 Wc, (N W).det ≠ 0 := (AMat.det hNa).continuousAt.eventually_ne hNdet
    filter_upwards [hτ, hGe, hNe] with W h1 h2 h3 h4 h5
    have h6 : y W = 0 := by
      have e1 : N W *ᵥ y W = 0 := by
        funext i
        have := congrArg (fun p : Point m => p i) h4
        exact this
      exact Matrix.eq_zero_of_mulVec_eq_zero h3 e1
    have h7 := hrec W h1
    rw [h6] at h7
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at h7
    have e11 : (tb U V (W' W)).toBlocks₁₁ = Matrix.diagonal σ := by
      have : (tb U V (W' W)).toBlocks₁₁ - Matrix.diagonal σ = 0 := by
        have := congrArg Matrix.toBlocks₁₁ h7; exact this.symm
      exact sub_eq_zero.1 this
    have e12 : (tb U V (W' W)).toBlocks₁₂ = 0 := by
      have : (tb U V (W' W)).toBlocks₁₂ - 0 = 0 := by
        have := congrArg Matrix.toBlocks₁₂ h7; exact this.symm
      rwa [sub_zero] at this
    have e21 : (tb U V (W' W)).toBlocks₂₁ = 0 := by
      have : (tb U V (W' W)).toBlocks₂₁ - 0 = 0 := by
        have := congrArg Matrix.toBlocks₂₁ h7; exact this.symm
      rwa [sub_zero] at this
    have e22 : (tb U V (W' W)).toBlocks₂₂ = seg (fac (Z W)) 0 (L + 1) := by
      rw [seg_zmap hU hV hd hE0 hEN hDN h2, e21, Matrix.zero_mul, Matrix.zero_mul, zero_add]
    have h8 : (tb U V (W' W)).rank = r := by
      rw [show tb U V (W' W) = rotT σ s (τ W) (tb U V W) from tb_rho hL hU hV (W, τ W), rank_rotT, rank_tb hU' hV', h5]
    rw [← Matrix.fromBlocks_toBlocks (tb U V (W' W)), e11, e12, e21, e22] at h8
    exact eq_zero_of_rank hσ h8

end LinearFlow
