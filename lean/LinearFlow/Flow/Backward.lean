module

public import LinearFlow.Flow.Jets
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Two solutions in a common compact set: earlier distances are controlled by later ones
-/

@[expose] public section


open Set Filter Topology
open DefinableGradient
open scoped NNReal

noncomputable section
namespace LinearFlow

variable {n : ℕ} {F : Point n → ℝ} {O K : Set (Point n)}

/-- `∇F` is Lipschitz on compact subsets of `O`. -/
theorem exists_lipschitz_gradient (hF : AnalyticOnNhd ℝ F O) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ L : ℝ≥0, LipschitzOnWith L (gradient F) K := by
  have h1 : LocallyLipschitzOn K (gradient F) := by
    intro x hx
    obtain ⟨L, t, ht, hL⟩ :=
      ((analytic_gradient hF x (hKO hx)).contDiffAt (n := 1)).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  exact h1.exists_lipschitzOnWith_of_compact hK

theorem IsFlowLine.continuousOn {x : ℝ → Point n} (h : IsFlowLine F O x) : ContinuousOn x (Ici 0) :=
  fun t ht => (h.deriv t ht).continuousWithinAt

/-- Backward Grönwall estimate. The constant depends only on `K`. -/
theorem backward_dist {L : ℝ≥0} (hL : LipschitzOnWith L (gradient F) K) {x x' : ℝ → Point n}
    (hx : IsFlowLine F O x) (hx' : IsFlowLine F O x') {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hxK : ∀ t ∈ Icc a b, x t ∈ K) (hxK' : ∀ t ∈ Icc a b, x' t ∈ K) :
    dist (x a) (x' a) ≤ dist (x b) (x' b) * Real.exp (L * (b - a)) := by
  -- reverse time
  have hrev : ∀ y : ℝ → Point n, IsFlowLine F O y →
      ContinuousOn (fun τ => y (b - τ)) (Icc 0 (b - a)) ∧
      ∀ τ ∈ Ico 0 (b - a), HasDerivWithinAt (fun τ => y (b - τ)) (gradient F (y (b - τ))) (Ici τ) τ := by
    intro y hy
    constructor
    · refine hy.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun τ hτ => ?_
      show 0 ≤ b - τ
      linarith [hτ.2]
    · intro τ hτ
      have h1 : 0 < b - τ := by linarith [hτ.2]
      have h2 : HasDerivAt (fun τ => b - τ) (-1) τ := by
        simpa using (hasDerivAt_id' τ).const_sub b
      have h3 := (hy.hasDerivAt h1).scomp τ h2
      have h4 : (-1 : ℝ) • -gradient F (y (b - τ)) = gradient F (y (b - τ)) := by simp
      rw [h4] at h3
      exact h3.hasDerivWithinAt
  obtain ⟨hc, hd⟩ := hrev x hx
  obtain ⟨hc', hd'⟩ := hrev x' hx'
  have hmem : ∀ y : ℝ → Point n, (∀ t ∈ Icc a b, y t ∈ K) → ∀ τ ∈ Ico 0 (b - a), y (b - τ) ∈ K :=
    fun y hy τ hτ => hy _ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => gradient F) (s := fun _ => K)
    (K := L) (δ := dist (x b) (x' b)) (fun _ _ => hL) hc hd (hmem x hxK) hc' hd' (hmem x' hxK')
    (by simp) (b - a) ⟨by linarith, le_rfl⟩
  simpa using h

/-- Two solutions that meet inside `K` agree at all earlier times spent in `K`. -/
theorem eq_of_meet {L : ℝ≥0} (hL : LipschitzOnWith L (gradient F) K) {x x' : ℝ → Point n}
    (hx : IsFlowLine F O x) (hx' : IsFlowLine F O x') {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hxK : ∀ t ∈ Icc a b, x t ∈ K) (hxK' : ∀ t ∈ Icc a b, x' t ∈ K) (h : x b = x' b) :
    x a = x' a := by
  have h1 := backward_dist hL hx hx' ha hab hxK hxK'
  rw [h, dist_self, zero_mul] at h1
  exact dist_le_zero.1 h1

end LinearFlow
