module

public import LinearFlow.Def.Deriv
public import DefinableGradient.Minimum

/-!
# Definable choice in families with compact fibres
-/

@[expose] public section


open Set WithLp Filter Topology
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal

noncomputable section
namespace LinearFlow

variable {S : OMinimal} {X Y : Type*} [Coord X] [Coord Y]

/-- A definable function given on the level of coordinates. -/
theorem dfn_of_coordinates {f : X → Y}
    (h : S.DefMap univ fun p : Point (Coord.dim X) => (toPt (f (toPt.symm p)) : Point (Coord.dim Y))) :
    Dfn S f := by
  have h1 := defP_graph.1 h
  refine iff_test h1 fun z => ?_
  let a : Point (Coord.dim X) := fstCoord (Coord.dim X) (Coord.dim Y) z
  let b : Point (Coord.dim Y) := last (Coord.dim X) (Coord.dim Y) z
  show a ∈ univ ∧ b = toPt (f (toPt.symm a)) ↔ toPt.symm b = f (toPt.symm a)
  rw [Equiv.symm_apply_eq]
  simp

/-- Definable choice, from DJK's selection on compact sublevels. -/
theorem exists_dfn_selection {P : X → Y → Prop} (hP : DefP S fun p : X × Y => P p.1 p.2)
    (hc : ∀ x, IsCompact {w : Point (Coord.dim Y) | P x (toPt.symm w)}) :
    ∃ Z : X → Y, Dfn S Z ∧ ∀ x, (∃ y, P x y) → P x (Z x) := by
  classical
  rcases Nat.eq_zero_or_pos (Coord.dim Y) with hY | hY
  · -- the target has one element
    have hsub : ∀ y y' : Y, y = y' := fun y y' => toPt.injective (by
      ext i; exact absurd i.isLt (by omega))
    refine ⟨fun _ => toPt.symm 0, Dfn.const _, fun x ⟨y, hy⟩ => ?_⟩
    rwa [hsub (toPt.symm 0) y]
  rcases Nat.eq_zero_or_pos (Coord.dim X) with hX | hX
  · have hsub : ∀ x x' : X, x = x' := fun x x' => toPt.injective (by
      ext i; exact absurd i.isLt (by omega))
    by_cases hex : ∃ x y, P x y
    · obtain ⟨x₀, y₀, h₀⟩ := hex
      refine ⟨fun _ => y₀, Dfn.const _, fun x _ => ?_⟩
      rwa [hsub x x₀]
    · refine ⟨fun _ => toPt.symm 0, Dfn.const _, fun x ⟨y, hy⟩ => (hex ⟨x, y, hy⟩).elim⟩
  let T : Set (Point (Coord.dim X)) := {p | ∃ y, P (toPt.symm p) y}
  have hT : S.DefSet T := DefP.exists (X := X) (Y := Y) hP
  let L : Set (Point (Coord.dim X + Coord.dim Y)) := {p | P (toPt.symm p : X × Y).1 (toPt.symm p : X × Y).2}
  have hL : S.DefSet L := hP
  have hcat : ∀ (t : Point (Coord.dim X)) (w : Point (Coord.dim Y)),
      concatenate t w ∈ L ↔ P (toPt.symm t) (toPt.symm w) := fun t w => by
    show P (toPt.symm (fstCoord _ _ _)) (toPt.symm (last _ _ _)) ↔ _
    rw [fstCoord_concat, last_concat]
  have hsub : L ⊆ image2 concatenate T (univ : Set (Point (Coord.dim Y))) := fun p hp =>
    ⟨fstCoord _ _ p, ⟨_, hp⟩, last _ _ p, mem_univ _, split_coords p⟩
  have hzero : S.DefScalar L fun _ => (0 : ℝ) :=
    (Dfn.const (S := S) (X := Point (Coord.dim X + Coord.dim Y)) (0:ℝ)).defScalar hL
  obtain ⟨Z, hZ, hsel, -⟩ := selection_on_compact_sublevel S ⟨_, hX⟩ ⟨_, hY⟩ T hT L hsub hL
    (fun _ => 0) hzero (fun t ⟨y, hy⟩ => ⟨toPt y, (hcat t _).2 (by simpa using hy)⟩)
    (fun t _ b => by
      by_cases hb : (0:ℝ) ≤ b
      · refine (congrArg IsCompact ?_).mpr (hc (toPt.symm t))
        ext w
        exact ⟨fun h => (hcat t w).1 h.1, fun h => ⟨(hcat t w).2 h, hb⟩⟩
      · refine (congrArg IsCompact ?_).mpr isCompact_empty
        ext w
        exact ⟨fun h => hb h.2, fun h => h.elim⟩)
  let Z' : Point (Coord.dim X) → Point (Coord.dim Y) := T.indicator Z
  have hZt : Dfn S Z' := dfn_indicator hZ
  refine ⟨fun x => toPt.symm (Z' (toPt x)), ?_, ?_⟩
  · apply dfn_of_coordinates
    have h1 := hZt.defMap (show S.DefSet univ from Test.true_test S _)
    refine (congrArg (S.DefMap univ) (funext fun p => ?_)).mpr h1
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rintro x ⟨y, hy⟩
    have hx : toPt x ∈ T := ⟨y, by rw [Equiv.symm_apply_apply]; exact hy⟩
    have h1 : Z' (toPt x) = Z (toPt x) := indicator_of_mem hx Z
    have h2 := (hcat _ _).1 (hsel (toPt x) hx).1
    show P x (toPt.symm (Z' (toPt x)))
    rw [h1]
    rwa [Equiv.symm_apply_apply] at h2

end LinearFlow
