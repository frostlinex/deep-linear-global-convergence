module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Integrating a derivative estimate along a Lipschitz path

The remark after Lemma 3.1: a bound that holds for almost every parameter can be integrated
against every nonnegative weight.
-/

@[expose] public section


open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal

noncomputable section
namespace LinearFlow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- If `|G'(τ) - ψ(τ) z| ≤ φ(τ)` for almost every `τ ∈ [0,1]`, then
`|G(1) - G(0) - (∫ψ) z| ≤ ∫φ`. -/
theorem norm_sub_weighted_le {G : ℝ → V} {K : ℝ≥0} (hG : LipschitzOnWith K G (Icc 0 1))
    {ψ φ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1)) (hφ : ContinuousOn φ (Icc 0 1)) (z : V)
    (h : ∀ᵐ τ : ℝ, τ ∈ Icc (0:ℝ) 1 → ∃ v, HasDerivWithinAt G v (Icc 0 1) τ ∧ ‖v - ψ τ • z‖ ≤ φ τ) :
    ‖G 1 - G 0 - (∫ τ in (0:ℝ)..1, ψ τ) • z‖ ≤ ∫ τ in (0:ℝ)..1, φ τ := by
  have h01 : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hψi : IntervalIntegrable ψ volume 0 1 := (h01 ▸ hψ).intervalIntegrable
  have hφi : IntervalIntegrable φ volume 0 1 := (h01 ▸ hφ).intervalIntegrable
  -- scalar version for a unit vector
  have key : ∀ u : V, ‖u‖ = 1 →
      ⟪u, G 1 - G 0 - (∫ τ in (0:ℝ)..1, ψ τ) • z⟫ ≤ ∫ τ in (0:ℝ)..1, φ τ := by
    intro u hu
    let g : ℝ → ℝ := fun τ => ⟪u, G τ⟫
    have hgL : LipschitzOnWith K g (uIcc 0 1) := by
      rw [h01]
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
      have h1 : g a - g b = ⟪u, G a - G b⟫ := by simp [g, inner_sub_right]
      rw [Real.dist_eq, h1]
      calc |⟪u, G a - G b⟫| ≤ ‖u‖ * ‖G a - G b‖ := abs_real_inner_le_norm _ _
        _ = dist (G a) (G b) := by rw [hu, one_mul, dist_eq_norm]
        _ ≤ K * dist a b := hG.dist_le_mul a ha b hb
    have hac := hgL.absolutelyContinuousOnInterval
    have hint := hac.integral_deriv_eq_sub
    have hgi : IntervalIntegrable (deriv g) volume 0 1 := hac.intervalIntegrable_deriv
    have h2 : ∫ τ in (0:ℝ)..1, (deriv g τ - ψ τ * ⟪u, z⟫) ≤ ∫ τ in (0:ℝ)..1, φ τ := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one (hgi.sub (hψi.mul_const _)) hφi ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [h, compl_mem_ae_iff.2 (measure_singleton (0:ℝ)),
        compl_mem_ae_iff.2 (measure_singleton (1:ℝ))] with τ hτ hτ0 hτ1 hmem
      obtain ⟨v, hv', hb⟩ := hτ hmem
      have hv : HasDerivAt G v τ := hv'.hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_ne hmem.1 (Ne.symm hτ0)) (lt_of_le_of_ne hmem.2 hτ1))
      have h3 : HasDerivAt g ⟪u, v⟫ τ := by
        simpa using (hasDerivAt_const τ u).inner ℝ hv
      rw [h3.deriv]
      calc ⟪u, v⟫ - ψ τ * ⟪u, z⟫ = ⟪u, v - ψ τ • z⟫ := by
            rw [inner_sub_right, inner_smul_right]
        _ ≤ ‖u‖ * ‖v - ψ τ • z‖ := real_inner_le_norm _ _
        _ ≤ φ τ := by rw [hu, one_mul]; exact hb
    rw [intervalIntegral.integral_sub hgi (hψi.mul_const _), hint,
      intervalIntegral.integral_mul_const] at h2
    have h3 : ⟪u, G 1 - G 0 - (∫ τ in (0:ℝ)..1, ψ τ) • z⟫ =
        g 1 - g 0 - (∫ τ in (0:ℝ)..1, ψ τ) * ⟪u, z⟫ := by
      simp [g, inner_sub_right, inner_smul_right]
    rw [h3]; exact h2
  set d := G 1 - G 0 - (∫ τ in (0:ℝ)..1, ψ τ) • z with hd
  by_cases h0 : d = 0
  · rw [h0, norm_zero]
    refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h] with τ hτ hmem
    obtain ⟨v, -, hb⟩ := hτ hmem
    exact (norm_nonneg _).trans hb
  · have h1 := key (‖d‖⁻¹ • d) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)])
    rwa [inner_smul_left, real_inner_self_eq_norm_sq, pow_two, RCLike.conj_to_real, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_mul] at h1

end LinearFlow
