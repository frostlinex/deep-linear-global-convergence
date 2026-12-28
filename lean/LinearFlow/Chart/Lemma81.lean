module

public import LinearFlow.Chart.Reduced
public import LinearFlow.Chart.Reduction

/-!
# Lemma 8.1

The data of (7.2) and (7.4) are collected in the structure `NormalForm`. They exist at every critical point
(Lemma 7.1(a)). If the missed singular values are not larger than the fitted ones, there are real analytic
coordinates `(φ, Z, z_pas)` near the point in which the loss has the form (8.1).
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ} {L p : ℕ}

/-- The residual widths `b 0 = r_X - r` and `b i = d i - r` for `i ≥ 1`. -/
def resW (d : ℕ → ℕ) (ρ r : ℕ) : ℕ → ℕ
  | 0 => ρ - r
  | i + 1 => d (i + 1) - r

/-- The data of (7.2) and (7.4) at the parameters `W`: the columns of `O` are an orthonormal basis of the row
space of `X`, and in the orthonormal bases given by the columns of `U` and `V` the product `Π̃ = Π(W) X O` is
`diag(S, 0)` and `M = Y O` is `diag(S, M_⊥)`, where `S = diag(σ)` is positive and `M_⊥` is rectangular diagonal
with the decreasing entries `s 0 ≥ s 1 ≥ … ≥ 0`. -/
structure NormalForm (X : Matrix (Fin (d 0)) (Fin p) ℝ) (Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ)
    (W : Point (nPar d (L + 1))) where
  r : ℕ
  O : Matrix (Fin p) (Fin X.rank) ℝ
  U : Matrix (Fin (d (L + 1))) (Fin r ⊕ Fin (d (L + 1) - r)) ℝ
  V : Matrix (Fin X.rank) (Fin r ⊕ Fin (X.rank - r)) ℝ
  σ : Fin r → ℝ
  s : ℕ → ℝ
  orthO : Oᵀ * O = 1
  row : X * O * Oᵀ = X
  inj : ∃ K : Matrix (Fin X.rank) (Fin (d 0)) ℝ, K * (X * O) = 1
  orthU : Uᵀ * U = 1
  orthU' : U * Uᵀ = 1
  orthV : Vᵀ * V = 1
  orthV' : V * Vᵀ = 1
  σ_pos : ∀ i, 0 < σ i
  s_nonneg : ∀ j, 0 ≤ s j
  s_anti : Antitone s
  product : pre (X * O) (fac W) (L + 1) = U * blk₀ (d (L + 1) - r) (X.rank - r) σ * Vᵀ
  target : Y * O = U * blk (d (L + 1) - r) (X.rank - r) σ s * Vᵀ

variable {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ} {W : Point (nPar d (L + 1))}

/-- **Lemma 7.1(a).** The normal form exists at every critical point. -/
theorem exists_normalForm (hcrit : gradient (loss X Y) W = 0) : Nonempty (NormalForm X Y W) := by
  obtain ⟨O, K, hO, hX, hK⟩ := exists_row_basis X
  obtain ⟨h1, h2⟩ := crit_eqs hcrit
  set T := pre X (fac W) (L + 1) with hT
  have hTt : pre (X * O) (fac W) (L + 1) = T * O := by rw [hT, pre, pre, Matrix.mul_assoc]
  have hTO : T * O * Oᵀ = T := by
    rw [hT, pre, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc X, hX]
  have e1 : (T * O - Y * O) * (T * O)ᵀ = 0 := by
    calc (T * O - Y * O) * (T * O)ᵀ = (T - Y) * (T * O * Oᵀ)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hTO, h1]
  have e2 : (T * O)ᵀ * (T * O - Y * O) = 0 := by
    set B := (suf (L + 1) (fac W) 0)ᵀ * (T - Y) with hB
    have h3 : B * O = 0 := by
      have h4 : B * O * (X * O)ᵀ = 0 := by
        calc B * O * (X * O)ᵀ = B * (X * O * Oᵀ)ᵀ := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = 0 := by rw [hX]; exact h2
      calc B * O = B * O * (K * (X * O))ᵀ := by rw [hK, Matrix.transpose_one, Matrix.mul_one]
        _ = B * O * (X * O)ᵀ * Kᵀ := by rw [Matrix.transpose_mul K, Matrix.mul_assoc (B * O)]
        _ = 0 := by rw [h4, Matrix.zero_mul]
    have h5 : T * O = suf (L + 1) (fac W) 0 * (X * O) := by rw [hT, pre, suf, Matrix.mul_assoc]
    calc (T * O)ᵀ * (T * O - Y * O) = (X * O)ᵀ * (B * O) := by
          rw [hB, ← Matrix.sub_mul]
          conv_lhs => rw [h5, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h3, Matrix.mul_zero]
  obtain ⟨r, -, -, U, V, σ, s, hU, hU', hV, hV', hσ, hs, hsa, hT', hM'⟩ := exists_normal_bases e1 e2
  exact ⟨⟨r, O, U, V, σ, s, hO, hX, ⟨K, hK⟩, hU, hU', hV, hV', hσ, hs, hsa, by rw [hTt]; exact hT', hM'⟩⟩

namespace NormalForm

/-- A factorization of an identity matrix bounds its size. -/
theorem le_of_mul_eq_one {a c : ℕ} {A : Matrix (Fin a) (Fin c) ℝ} {B : Matrix (Fin c) (Fin a) ℝ} (h : A * B = 1) : a ≤ c := by
  have h1 : (1 : Matrix (Fin a) (Fin a) ℝ).rank = a := by rw [Matrix.rank_one, Fintype.card_fin]
  rw [← h] at h1
  calc a = _ := h1.symm
    _ ≤ A.rank := Matrix.rank_mul_le_left _ _
    _ ≤ c := Matrix.rank_le_width _

variable (h : NormalForm X Y W)
include h

theorem r_le_rank : h.r ≤ X.rank := by
  have h1 : h.V.toCols₁ᵀ * h.V.toCols₁ = 1 := by
    ext i j; exact congrFun (congrFun h.orthV (Sum.inl i)) (Sum.inl j) |>.trans (by simp [Matrix.one_apply])
  exact le_of_mul_eq_one h1

/-- The fitted block, and the factorization of the identity through a layer. -/
theorem fitted_block : h.U.toCols₁ᵀ * pre (X * h.O) (fac W) (L + 1) * h.V.toCols₁ = Matrix.diagonal h.σ := by
  have h1 : h.Uᵀ * pre (X * h.O) (fac W) (L + 1) * h.V = blk₀ (d (L + 1) - h.r) (X.rank - h.r) h.σ := by
    rw [h.product]
    calc h.Uᵀ * (h.U * blk₀ (d (L + 1) - h.r) (X.rank - h.r) h.σ * h.Vᵀ) * h.V
        = (h.Uᵀ * h.U) * blk₀ (d (L + 1) - h.r) (X.rank - h.r) h.σ * (h.Vᵀ * h.V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h.orthU, h.orthV, Matrix.one_mul, Matrix.mul_one]
  ext i j
  exact congrFun (congrFun h1 (Sum.inl i)) (Sum.inl j)

theorem r_le_width {i : ℕ} (hi : i ≤ L + 1) : h.r ≤ d i := by
  let S' : Matrix (Fin h.r) (Fin h.r) ℝ := Matrix.diagonal fun i => (h.σ i)⁻¹
  have h1 : S' * h.U.toCols₁ᵀ * suf (L + 1) (fac W) i * (pre (X * h.O) (fac W) i * h.V.toCols₁) = 1 := by
    calc S' * h.U.toCols₁ᵀ * suf (L + 1) (fac W) i * (pre (X * h.O) (fac W) i * h.V.toCols₁)
        = S' * (h.U.toCols₁ᵀ * (suf (L + 1) (fac W) i * pre (X * h.O) (fac W) i) * h.V.toCols₁) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [suf_mul_pre hi, h.fitted_block, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext i; exact inv_mul_cancel₀ (h.σ_pos i).ne'
  exact le_of_mul_eq_one h1

/-- The widths of the reduced network are `r + b i`. -/
theorem widths {i : ℕ} (hi : i ≤ L + 1) : redW d X.rank i = h.r + resW d X.rank h.r i := by
  cases i with
  | zero => have := h.r_le_rank; show X.rank = h.r + (X.rank - h.r); omega
  | succ i => have := h.r_le_width hi; show d (i + 1) = h.r + (d (i + 1) - h.r); omega

end NormalForm

/-- In a chart in which the loss is `½ |φ|² + g(Z)`, the coordinate `φ` vanishes at every critical point. -/
theorem phi_eq_zero_of_critical {n m k N' : ℕ} {F : Point n → ℝ} {g : Point N' → ℝ}
    (Ψ : OpenPartialHomeomorph (Point n) ((Point m × Point N') × EuclideanSpace ℝ (Fin k)))
    (hsymm : ∀ z ∈ Ψ.target, AnalyticAt ℝ Ψ.symm z) (hF : Differentiable ℝ F)
    (hform : ∀ V ∈ Ψ.source, F V = 1 / 2 * ‖(Ψ V).1.1‖ ^ 2 + g (Ψ V).1.2) {V : Point n} (hV : V ∈ Ψ.source)
    (hcrit : gradient F V = 0) : (Ψ V).1.1 = 0 := by
  set z₀ := Ψ V with hz₀
  have hz₀t : z₀ ∈ Ψ.target := Ψ.map_source hV
  let v : (Point m × Point N') × EuclideanSpace ℝ (Fin k) := ((z₀.1.1, 0), 0)
  let z : ℝ → (Point m × Point N') × EuclideanSpace ℝ (Fin k) := fun t => z₀ + t • v
  have hz : HasDerivAt z v 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z₀
    rw [one_smul] at h; exact h
  have hz0 : z 0 = z₀ := by simp [z]
  have h1 : HasDerivAt (fun t => Ψ.symm (z t)) (fderiv ℝ Ψ.symm z₀ v) 0 := by
    have h2 : HasFDerivAt Ψ.symm (fderiv ℝ Ψ.symm z₀) (z 0) := by
      rw [hz0]; exact (hsymm z₀ hz₀t).differentiableAt.hasFDerivAt
    exact h2.comp_hasDerivAt (0:ℝ) hz
  have hV0 : Ψ.symm (z 0) = V := by rw [hz0]; exact Ψ.left_inv hV
  have h3 : HasDerivAt (fun t => F (Ψ.symm (z t))) 0 0 := by
    have h4 : HasFDerivAt F (fderiv ℝ F V) (Ψ.symm (z 0)) := by rw [hV0]; exact (hF V).hasFDerivAt
    have h5 := h4.comp_hasDerivAt (0:ℝ) h1
    have h6 : fderiv ℝ F V = 0 := by
      have h7 : ∀ ξ, fderiv ℝ F V ξ = 0 := fun ξ => by
        have h8 : ⟪gradient F V, ξ⟫ = fderiv ℝ F V ξ := InnerProductSpace.toDual_symm_apply
        rw [← h8, hcrit, inner_zero_left]
      ext ξ; exact h7 ξ
    rw [h6] at h5
    exact h5
  have h4 : HasDerivAt (fun t => F (Ψ.symm (z t))) (‖z₀.1.1‖ ^ 2) 0 := by
    have hev : ∀ᶠ t in 𝓝 (0:ℝ), z t ∈ Ψ.target := by
      have : Tendsto z (𝓝 0) (𝓝 z₀) := by
        have := hz.continuousAt.tendsto; rwa [hz0] at this
      exact this.eventually (Ψ.open_target.mem_nhds hz₀t)
    have h5 : HasDerivAt (fun t : ℝ => 1 / 2 * ((1 + t) ^ 2 * ‖z₀.1.1‖ ^ 2) + g z₀.1.2) (‖z₀.1.1‖ ^ 2) 0 := by
      have h6 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2) (2 * (1 + 0) ^ 1 * 1) 0 := by
        exact (((hasDerivAt_id (0:ℝ)).const_add 1).pow 2).congr_deriv (by norm_num)
      refine (((h6.mul_const (‖z₀.1.1‖ ^ 2)).const_mul (1 / 2)).add_const (g z₀.1.2)).congr_deriv ?_
      ring
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    rw [hform _ (Ψ.map_target ht), Ψ.right_inv ht]
    have e1 : (z t).1.1 = (1 + t) • z₀.1.1 := by
      show z₀.1.1 + t • z₀.1.1 = _
      rw [add_smul, one_smul]
    have e2 : (z t).1.2 = z₀.1.2 := by
      show z₀.1.2 + t • (0 : Point N') = _
      rw [smul_zero, add_zero]
    rw [e1, e2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h5 := h4.unique h3
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)

/-- **Lemma 8.1.** Near a point with a normal form in which the missed singular values are not larger than the
fitted ones there are real analytic coordinates `z = (φ, Z, z_pas)` of the parameter space, where `Z` collects
the entries of matrices `Z_{i+1}` of the sizes `b (i+1) × b i`, such that
`F = F(W_c) + ½ |φ|² - ⟨M_⊥, Q⟩ + ½ |Q|²` with `Q = Z_N ⋯ Z_1`. At `W_c` one has `φ = 0` and `Q = 0`, and the same
holds at every critical point in the domain at which `Π̃` has rank `r`. -/
theorem factor_chart (hL : 1 ≤ L) (h : NormalForm X Y W)
    (hle : ∀ i j, j < X.rank - h.r → j < d (L + 1) - h.r → h.s j ≤ h.σ i) :
    ∃ (m k : ℕ) (Ψ : OpenPartialHomeomorph (Point (nPar d (L + 1)))
      ((Point m × Point (nPar (resW d X.rank h.r) (L + 1))) × EuclideanSpace ℝ (Fin k))),
      W ∈ Ψ.source ∧ (∀ W' ∈ Ψ.source, AnalyticAt ℝ Ψ W') ∧ (∀ z ∈ Ψ.target, AnalyticAt ℝ Ψ.symm z) ∧
      (∀ W' ∈ Ψ.source, loss X Y W' = loss X Y W + 1 / 2 * ‖(Ψ W').1.1‖ ^ 2 -
        ip (rdiag _ _ h.s) (seg (fac (Ψ W').1.2) 0 (L + 1)) +
          1 / 2 * ip (seg (fac (Ψ W').1.2) 0 (L + 1)) (seg (fac (Ψ W').1.2) 0 (L + 1))) ∧
      ((Ψ W).1.1 = 0 ∧ seg (fac (Ψ W).1.2) 0 (L + 1) = 0) ∧
      ∀ W' ∈ Ψ.source, gradient (loss X Y) W' = 0 → (pre (X * h.O) (fac W') (L + 1)).rank = h.r →
        (Ψ W').1.1 = 0 ∧ seg (fac (Ψ W').1.2) 0 (L + 1) = 0 := by
  obtain ⟨K, hK⟩ := h.inj
  let P := redL (d := d) L (X * h.O)
  have hP : Function.Surjective P := redL_surjective hK
  let U : Matrix (Fin (redW d X.rank (L + 1))) (Fin h.r ⊕ Fin (resW d X.rank h.r (L + 1))) ℝ := h.U
  let V : Matrix (Fin (redW d X.rank 0)) (Fin h.r ⊕ Fin (resW d X.rank h.r 0)) ℝ := h.V
  let Mp := rdiag (resW d X.rank h.r (L + 1)) (resW d X.rank h.r 0) h.s
  have hcrit : seg (fac (P W)) 0 (L + 1) = U * blk₀ (resW d X.rank h.r (L + 1)) (resW d X.rank h.r 0) h.σ * Vᵀ :=
    (seg_redL (X * h.O) W).trans h.product
  have hM : (redY (Y * h.O) : Matrix (Fin (redW d X.rank (L + 1))) (Fin (redW d X.rank 0)) ℝ) =
      U * blk (resW d X.rank h.r (L + 1)) (resW d X.rank h.r 0) h.σ h.s * Vᵀ := h.target
  obtain ⟨m, φ, Z, hφ, hZ, hsurj, hφ0, hZ0, hform, hrank⟩ := exists_normal_form (d := redW d X.rank)
    (b := resW d X.rank h.r) (U := U) (V := V) hL (fun i hi => h.widths hi) h.orthU h.orthU' h.orthV h.orthV'
    h.σ_pos h.s_nonneg hle hcrit
  -- pull back along the linear map to the reduced network
  have hPc : Tendsto P (𝓝 W) (𝓝 (P W)) := P.continuous.tendsto W
  let G : Point (nPar d (L + 1)) → Point m × Point (nPar (resW d X.rank h.r) (L + 1)) := fun W' => (φ (P W'), Z (P W'))
  have hG0 : AnalyticAt ℝ (fun w => (φ w, Z w)) (P W) := hφ.prod hZ
  have hG : AnalyticAt ℝ G W := AnalyticAt.comp (g := fun w => (φ w, Z w)) hG0 (P.analyticAt W)
  have hGsurj : Function.Surjective (fderiv ℝ G W) := by
    have e1 : HasFDerivAt G ((fderiv ℝ (fun w => (φ w, Z w)) (P W)).comp P) W :=
      HasFDerivAt.comp (g := fun w => (φ w, Z w)) (f := P) W hG0.differentiableAt.hasFDerivAt P.hasFDerivAt
    rw [e1.fderiv]
    exact hsurj.comp hP
  obtain ⟨k, Ψ, hWs, hsub, ha, ha', hΨ⟩ := exists_chart_of_submersion hG hGsurj
    (Filter.inter_mem (hPc.eventually hform) (hPc.eventually hrank))
  have h1 : ∀ V, (Ψ V).1.1 = φ (P V) := fun V => congrArg Prod.fst (hΨ V)
  have h2 : ∀ V, (Ψ V).1.2 = Z (P V) := fun V => congrArg Prod.snd (hΨ V)
  -- the loss
  let c := 1 / 2 * ip (Y - Y * h.O * h.Oᵀ) (Y - Y * h.O * h.Oᵀ)
  have hloss : ∀ V ∈ Ψ.source, loss X Y V = 1 / 2 * ‖(Ψ V).1.1‖ ^ 2 +
      (1 / 2 * ip (seg (fac (Ψ V).1.2) 0 (L + 1) - Mp) (seg (fac (Ψ V).1.2) 0 (L + 1) - Mp) + c) := by
    intro V hV
    have e1 := (hsub hV).1
    have e2 : loss (d := redW d X.rank) (N := L + 1) 1 (redY (Y * h.O)) (P V) =
        1 / 2 * ‖φ (P V)‖ ^ 2 + loss (N := L + 1) 1 Mp (Z (P V)) := by rw [hM]; exact e1
    rw [loss_reduced Y h.orthO h.row V, e2, h1, h2, loss, pre_one]
    ring
  have hval : loss X Y W = 1 / 2 * ip Mp Mp + c := by
    rw [hloss W hWs, h1, h2, hφ0, hZ0, norm_zero, zero_sub, ip_neg_left, ip_comm, ip_neg_left]
    ring
  refine ⟨m, k, Ψ, hWs, ha, ha', fun V hV => ?_, ⟨by rw [h1]; exact hφ0, by rw [h2]; exact hZ0⟩, fun V hV hc hr => ?_⟩
  · rw [hloss V hV, hval, ip_sub_left, ip_sub_right, ip_sub_right, ip_comm _ Mp]
    show _ = _ - ip Mp _ + _
    ring
  · have e1 : (Ψ V).1.1 = 0 := phi_eq_zero_of_critical (F := loss X Y)
      (g := fun ζ => 1 / 2 * ip (seg (fac ζ) 0 (L + 1) - Mp) (seg (fac ζ) 0 (L + 1) - Mp) + c) Ψ ha'
      (fun V => (analytic_loss V (mem_univ _)).differentiableAt) hloss hV hc
    refine ⟨e1, ?_⟩
    have e2 := (hsub hV).2
    rw [h2]
    refine e2 (by rw [← h1]; exact e1) ?_
    rw [seg_redL]; exact hr

end LinearFlow
