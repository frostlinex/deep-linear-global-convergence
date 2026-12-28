module

public import LinearFlow.Network.Critical

/-!
# Two layers

For `N = 2` every critical point that is not a global minimizer is a strict saddle (Section 1.2 and the
last claim of Lemma 9.1).
-/

@[expose] public section


open Matrix Set
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ} {p : ℕ} {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d 2)) (Fin p) ℝ}

/-- For two layers the Hessian at a nonglobal critical point has a negative direction. -/
theorem strict_saddle_two_layers {W : Point (nPar d 2)} (hcrit : gradient (loss X Y) W = 0)
    (hnot : ¬ IsGlobalMin X Y W) : ∃ ξ, ⟪fderiv ℝ (gradient (loss X Y)) W ξ, ξ⟫ < 0 := by
  by_contra h
  push Not at h
  obtain ⟨r, C, ι, hdet, -, hseg, hprj⟩ := saddle_frame (L := 1) le_rfl hcrit h hnot
  refine hprj 1 le_rfl le_rfl ?_
  rw [← hseg, rseg, seg_self, Matrix.mul_one, prj_mul_prj (kap_mul_kap hdet) (by norm_num)]

end LinearFlow
