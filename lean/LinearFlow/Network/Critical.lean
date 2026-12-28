module

public import LinearFlow.Defs
public import LinearFlow.Network.Loss
public import LinearFlow.Network.Bottleneck
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Critical points that are not global minimizers

At a critical point of the loss with positive semidefinite Hessian that is not a global minimizer
there is a frame with rational constants `C`, `ι` for which the interior product vanishes and the
idempotents of the hidden layers do not.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

/-- A real matrix with rational entries. -/
def ratM {a b : Type*} (M : Matrix a b ℚ) : Matrix a b ℝ := M.map (Rat.cast : ℚ → ℝ)

theorem denseRange_ratM (a b : ℕ) : DenseRange (ratM : Matrix (Fin a) (Fin b) ℚ → Matrix (Fin a) (Fin b) ℝ) := by
  have h : DenseRange (Pi.map fun _ : Fin a => Pi.map fun _ : Fin b => (Rat.cast : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => DenseRange.piMap fun _ => Rat.denseRange_cast
  exact h

/-- Rank factorization with one-sided inverses. -/
theorem exists_rank_factorization {q p : ℕ} (T : Matrix (Fin q) (Fin p) ℝ) :
    ∃ (r : ℕ) (P : Matrix (Fin q) (Fin r) ℝ) (G : Matrix (Fin r) (Fin p) ℝ)
      (C : Matrix (Fin r) (Fin q) ℝ) (ι : Matrix (Fin p) (Fin r) ℝ),
      T = P * G ∧ C * P = 1 ∧ G * ι = 1 := by
  classical
  let f := T.mulVecLin
  let r := Module.finrank ℝ (LinearMap.range f)
  let φ : LinearMap.range f ≃ₗ[ℝ] (Fin r → ℝ) := (Module.finBasis ℝ (LinearMap.range f)).equivFun
  let u : (Fin r → ℝ) →ₗ[ℝ] (Fin q → ℝ) := (LinearMap.range f).subtype ∘ₗ φ.symm.toLinearMap
  let v : (Fin p → ℝ) →ₗ[ℝ] (Fin r → ℝ) := φ.toLinearMap ∘ₗ f.rangeRestrict
  have huv : u ∘ₗ v = f := LinearMap.ext fun x => by simp [u, v]
  have hu : LinearMap.ker u = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact (Submodule.injective_subtype _).comp φ.symm.injective
  have hv : LinearMap.range v = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact φ.surjective.comp f.surjective_rangeRestrict
  obtain ⟨u', hu'⟩ := LinearMap.exists_leftInverse_of_injective u hu
  obtain ⟨v', hv'⟩ := LinearMap.exists_rightInverse_of_surjective v hv
  refine ⟨r, LinearMap.toMatrix' u, LinearMap.toMatrix' v, LinearMap.toMatrix' u', LinearMap.toMatrix' v',
    ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, huv, Matrix.toMatrix'_mulVecLin]
  · rw [← LinearMap.toMatrix'_comp, hu', LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hv', LinearMap.toMatrix'_id]

/-- Every matrix has a rational frame. -/
theorem exists_frame {q p : ℕ} (T : Matrix (Fin q) (Fin p) ℝ) :
    ∃ (r : ℕ) (C : Matrix (Fin r) (Fin q) ℚ) (ι : Matrix (Fin p) (Fin r) ℚ),
      (ratM C * T * ratM ι).det ≠ 0 ∧ T * kap (ratM C) (ratM ι) T * T = T := by
  obtain ⟨r, P, G, C₀, ι₀, rfl, hC, hι⟩ := exists_rank_factorization T
  have hcont : Continuous fun z : Matrix (Fin r) (Fin q) ℝ × Matrix (Fin p) (Fin r) ℝ =>
      (z.1 * (P * G) * z.2).det := by fun_prop
  have hopen : IsOpen {z : Matrix (Fin r) (Fin q) ℝ × Matrix (Fin p) (Fin r) ℝ |
      (z.1 * (P * G) * z.2).det ≠ 0} := isOpen_ne_fun hcont continuous_const
  have hne : {z : Matrix (Fin r) (Fin q) ℝ × Matrix (Fin p) (Fin r) ℝ |
      (z.1 * (P * G) * z.2).det ≠ 0}.Nonempty := by
    refine ⟨(C₀, ι₀), ?_⟩
    have : C₀ * (P * G) * ι₀ = 1 := by
      calc C₀ * (P * G) * ι₀ = (C₀ * P) * (G * ι₀) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hC, hι, Matrix.one_mul]
    show (C₀ * (P * G) * ι₀).det ≠ 0
    rw [this, Matrix.det_one]; exact one_ne_zero
  obtain ⟨⟨C, ι⟩, hz⟩ := ((denseRange_ratM r q).prodMap (denseRange_ratM p r)).exists_mem_open hopen hne
  have hdet : (ratM C * (P * G) * ratM ι).det ≠ 0 := hz
  refine ⟨r, C, ι, hdet, ?_⟩
  have h1 : ratM C * (P * G) * ratM ι = (ratM C * P) * (G * ratM ι) := by
    simp only [Matrix.mul_assoc]
  have h2 : (ratM C * P).det ≠ 0 ∧ (G * ratM ι).det ≠ 0 := by
    rw [h1, Matrix.det_mul] at hdet
    exact ⟨left_ne_zero_of_mul hdet, right_ne_zero_of_mul hdet⟩
  rw [kap, h1, Matrix.mul_inv_rev]
  calc P * G * (ratM ι * ((G * ratM ι)⁻¹ * (ratM C * P)⁻¹) * ratM C) * (P * G)
      = P * (((G * ratM ι) * (G * ratM ι)⁻¹) * ((ratM C * P)⁻¹ * (ratM C * P))) * G := by
        simp only [Matrix.mul_assoc]
    _ = P * G := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h2.2),
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h2.1), Matrix.one_mul, Matrix.mul_one]

variable {d : ℕ → ℕ} {p L : ℕ} {X : Matrix (Fin (d 0)) (Fin p) ℝ}
  {Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ}

/-- The equations of a critical point. -/
theorem crit_eqs {W : Point (nPar d (L + 1))} (h : gradient (loss X Y) W = 0) :
    (pre X (fac W) (L + 1) - Y) * (pre X (fac W) (L + 1))ᵀ = 0 ∧
      (suf (L + 1) (fac W) 0)ᵀ * (pre X (fac W) (L + 1) - Y) * Xᵀ = 0 := by
  have h1 : ∀ l < L + 1, gradFac X Y (fac W) l = 0 := by
    intro l hl
    rw [gradient_loss] at h
    rw [← fac_vec (N := L + 1) (gradFac X Y (fac W)) hl, h]
    ext a b; rw [fac_apply _ hl]; rfl
  constructor
  · have h2 := h1 L (Nat.lt_succ_self L)
    rw [gradFac, suf_self, Matrix.transpose_one, Matrix.one_mul] at h2
    rw [pre_succ, Matrix.transpose_mul, ← pre_succ, ← Matrix.mul_assoc, h2, Matrix.zero_mul]
  · have h2 := h1 0 (Nat.succ_pos L)
    rw [gradFac, pre_zero] at h2
    rw [suf_first (Nat.succ_pos L), Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ Xᵀ, h2, Matrix.mul_zero]

/-- The frame at a critical point that is not a global minimizer and has a positive semidefinite
Hessian. -/
theorem saddle_frame (hL : 1 ≤ L) {W : Point (nPar d (L + 1))} (hcrit : gradient (loss X Y) W = 0)
    (hpsd : ∀ ξ, 0 ≤ ⟪fderiv ℝ (gradient (loss X Y)) W ξ, ξ⟫) (hnot : ¬ IsGlobalMin X Y W) :
    ∃ (r : ℕ) (C : Matrix (Fin r) (Fin (d (L + 1))) ℚ) (ι : Matrix (Fin p) (Fin r) ℚ),
      (ratM C * pre X (fac W) (L + 1) * ratM ι).det ≠ 0 ∧
      gg X (L + 1) Y (fac W) (kap (ratM C) (ratM ι) (pre X (fac W) (L + 1))) 0 ≠ 0 ∧
      rseg X (L + 1) (fac W) (kap (ratM C) (ratM ι) (pre X (fac W) (L + 1))) 1 L = 0 ∧
      ∀ i, 1 ≤ i → i ≤ L → prj X (L + 1) (fac W) (kap (ratM C) (ratM ι) (pre X (fac W) (L + 1))) i ≠ 0 := by
  obtain ⟨r, C, ι, hdet, hfit⟩ := exists_frame (pre X (fac W) (L + 1))
  obtain ⟨h1, h2⟩ := crit_eqs hcrit
  have hκ := kap_mul_kap hdet
  have hsv : ∀ M M', 0 ≤ sv X (L + 1) Y (fac W) 0 L M M' := fun M M' => by
    rw [← hessian_loss W (by omega) (Nat.lt_succ_self L)]; exact hpsd _
  have hgg : gg X (L + 1) Y (fac W) (kap (ratM C) (ratM ι) (pre X (fac W) (L + 1))) 0 ≠ 0 := by
    intro h
    refine hnot fun W' => ?_
    have := isMin_of_gg_eq_zero hfit h1 h2 h (seg (fac W') 0 (L + 1))
    rw [loss, loss]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  refine ⟨r, C, ι, hdet, hgg, rseg_eq_zero_of_psd hL hκ hfit hsv hgg, fun i hi hiL h => hnot fun W' => ?_⟩
  have := isMin_of_prj_eq_zero hi hiL h1 h2 hsv h (fac W')
  rw [loss, loss]
  exact mul_le_mul_of_nonneg_left this (by norm_num)

end LinearFlow
