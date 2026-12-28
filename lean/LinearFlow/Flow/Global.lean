module

public import LinearFlow.Flow.Tame
public import LinearFlow.Flow.Backward
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Global solutions of the gradient flow

A solution exists for all times `t ≥ 0` if all solutions of the flows `x' = -χ(x) ∇F(x)` with
`χ ≥ 0` and with the same initial point satisfy a common bound.
-/

@[expose] public section


open Set Filter Topology
open DefinableGradient
open scoped NNReal

noncomputable section
namespace LinearFlow

variable {n : ℕ} {F : Point n → ℝ}

/-- Solutions are unique. -/
theorem IsFlowLine.unique (hF : AnalyticOnNhd ℝ F univ) {x x' : ℝ → Point n}
    (hx : IsFlowLine F univ x) (hx' : IsFlowLine F univ x') (h : x 0 = x' 0) {t : ℝ} (ht : 0 ≤ t) :
    x t = x' t := by
  have hc : ∀ y : ℝ → Point n, IsFlowLine F univ y → ContinuousOn y (Icc 0 t) := fun y hy =>
    hy.continuousOn.mono Icc_subset_Ici_self
  have hK : IsCompact (x '' Icc 0 t ∪ x' '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn (hc x hx)).union (isCompact_Icc.image_of_continuousOn (hc x' hx'))
  obtain ⟨L, hL⟩ := exists_lipschitz_gradient hF hK (subset_univ _)
  have hd : ∀ y : ℝ → Point n, IsFlowLine F univ y → ∀ s ∈ Ico 0 t,
      HasDerivWithinAt y (-gradient F (y s)) (Ici s) s := fun y hy s hs =>
    (hy.deriv s hs.1).mono (Ici_subset_Ici.2 hs.1)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ y => -gradient F y)
    (s := fun _ => x '' Icc 0 t ∪ x' '' Icc 0 t) (K := L) (fun _ _ => hL.neg) (hc x hx) (hd x hx)
    (fun s hs => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self hs))) (hc x' hx') (hd x' hx')
    (fun s hs => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self hs))) h ⟨ht, le_rfl⟩

/-- A bounded and globally Lipschitz vector field has global solutions. -/
theorem exists_global_of_lipschitz {g : Point n → Point n} {K M : ℝ≥0} (hg : LipschitzWith K g)
    (hM : ∀ y, ‖g y‖ ≤ M) (x₀ : Point n) :
    ∃ x : ℝ → Point n, x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt x (g (x t)) (Ici 0) t := by
  have hT : ∀ T : ℝ, 0 ≤ T → ∃ α : ℝ → Point n, α 0 = x₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt α (g (α t)) (Icc 0 T) t := by
    intro T hT
    have hP : IsPicardLindelof (fun _ => g) (tmin := 0) (tmax := T) ⟨0, le_rfl, hT⟩ x₀
        (M * T.toNNReal) 0 M K := by
      refine IsPicardLindelof.of_time_independent (fun y _ => hM y) (hg.lipschitzOnWith) ?_
      simp [hT]
    exact hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose! α h0 hα using hT
  have hagree : ∀ S T t : ℝ, 0 ≤ t → t ≤ S → t ≤ T → α S t = α T t := by
    intro S T t ht hS hT
    have hd : ∀ T, t ≤ T → ∀ s ∈ Ico 0 t, HasDerivWithinAt (α T) (g (α T s)) (Ici s) s := by
      intro T hT s hs
      exact (hα T (ht.trans hT) s ⟨hs.1, hs.2.le.trans hT⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1, hs.2.trans_le hT⟩)
    have hc : ∀ T, t ≤ T → ContinuousOn (α T) (Icc 0 t) := fun T hT s hs =>
      ((hα T (ht.trans hT) s ⟨hs.1, hs.2.trans hT⟩).continuousWithinAt).mono (Icc_subset_Icc_right hT)
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => g) (s := fun _ => univ) (K := K)
      (fun _ _ => hg.lipschitzOnWith) (hc S hS) (hd S hS) (fun _ _ => mem_univ _) (hc T hT) (hd T hT)
      (fun _ _ => mem_univ _) (by rw [h0 S (ht.trans hS), h0 T (ht.trans hT)]) ⟨ht, le_rfl⟩
  refine ⟨fun t => α (t + 1) t, by simpa using h0 (0 + 1) (by norm_num), fun t ht => ?_⟩
  have e1 : α (t + 1) t = α (t + 2) t := hagree _ _ t ht (by linarith) (by linarith)
  have h1 : HasDerivWithinAt (α (t + 2)) (g (α (t + 2) t)) (Ici 0) t := by
    refine (hα (t + 2) (by linarith) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  show HasDerivWithinAt (fun t => α (t + 1) t) (g (α (t + 1) t)) (Ici 0) t
  rw [e1]
  refine h1.congr_of_eventuallyEq ?_ e1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one t))]
    with s hs hs'
  have hs1 : s < t + 1 := hs'
  exact hagree _ _ s hs (by linarith) (by linarith)

/-- Global existence from a bound for the slowed down flows. -/
theorem exists_flow_of_bound (hF : AnalyticOnNhd ℝ F univ) (x₀ : Point n) (ρ : ℝ)
    (hap : ∀ χ : Point n → ℝ, (∀ y, 0 ≤ χ y) → ∀ x : ℝ → Point n, x 0 = x₀ →
      (∀ t, 0 ≤ t → HasDerivWithinAt x (-(χ (x t) • gradient F (x t))) (Ici 0) t) →
        ∀ t, 0 ≤ t → ‖x t‖ ≤ ρ) :
    ∃ x, IsFlowLine F univ x ∧ x 0 = x₀ ∧ ∀ t, 0 ≤ t → ‖x t‖ ≤ ρ := by
  let χ : ContDiffBump (0 : Point n) :=
    ⟨|ρ| + 1, |ρ| + 2, by positivity, by linarith⟩
  have hgrad : ContDiff ℝ 1 (gradient F) := contDiff_iff_contDiffAt.2 fun y =>
    (analytic_gradient hF y (mem_univ y)).contDiffAt
  have hsm : ContDiff ℝ 1 fun y => -(χ y • gradient F y) := (χ.contDiff.smul hgrad).neg
  have hsupp : HasCompactSupport fun y => -(χ y • gradient F y) :=
    (χ.hasCompactSupport.smul_right (f' := gradient F)).neg
  obtain ⟨K, hK⟩ := hsm.lipschitzWith_of_hasCompactSupport hsupp one_ne_zero
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hsm.continuous
  obtain ⟨x, hx0, hx⟩ := exists_global_of_lipschitz hK (M := M.toNNReal)
    (fun y => (hM y).trans (Real.le_coe_toNNReal M)) x₀
  have hb := hap χ (fun y => χ.nonneg) x hx0 hx
  refine ⟨x, ⟨fun _ _ => mem_univ _, fun t ht => ?_⟩, hx0, hb⟩
  have h1 : χ (x t) = 1 := χ.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff]
    exact (hb t ht).trans ((le_abs_self ρ).trans (by simp [χ])))
  have h2 := hx t ht
  rwa [h1, one_smul] at h2

end LinearFlow
