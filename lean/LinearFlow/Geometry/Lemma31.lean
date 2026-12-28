module

public import LinearFlow.Def.Paths
public import LinearFlow.Geometry.CtrlCover

/-!
# Lemma 3.1 in the form used by the comparison theorem
-/

@[expose] public section


open Set WithLp Filter Topology MeasureTheory
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal
open scoped NNReal

noncomputable section
namespace LinearFlow

/-- **Lemma 3.1** holds in every o-minimal structure. -/
theorem controlledPaths (S : OMinimal) : ControlledPaths S := by
  intro p j D hD δ hδ
  have hA : DefP S fun z : Point p × Point j => concatenate z.1 z.2 ∈ D := by
    refine iff_test hD fun q => ?_
    show q ∈ D ↔ concatenate (fstCoord p j q) (last p j q) ∈ D
    rw [split_coords]
  obtain ⟨ι, _, Q, hQ, hDQ⟩ := ctrlCover S j (Point p) _ hA δ hδ
  let W : ι → Set (Point (p + j)) := fun i => {z | Q i (fstCoord p j z, last p j z)}
  have hmem : ∀ i e x, concatenate e x ∈ W i ↔ Q i (e, x) := fun i e x => by
    show Q i (fstCoord p j (concatenate e x), last p j (concatenate e x)) ↔ _
    rw [fstCoord_concat, last_concat]
  refine ⟨range W, finite_range W, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact (hQ i).1
  · ext z
    have h1 := hDQ (fstCoord p j z, last p j z)
    simp only [split_coords] at h1
    rw [sUnion_range, mem_iUnion]
    exact h1.symm
  · rintro _ ⟨i, rfl⟩ e x₀ x₁ h₀ h₁
    obtain ⟨π, hπ⟩ := (hQ i).2 e x₀ ((hmem i e x₀).1 h₀) x₁ ((hmem i e x₁).1 h₁)
    obtain ⟨hlip, hder⟩ := hπ.ae_deriv hδ.le
    exact ⟨π, hlip, hπ.zero, hπ.one, fun τ hτ => (hmem i e _).2 (hπ.mem τ hτ), hder⟩


end LinearFlow
