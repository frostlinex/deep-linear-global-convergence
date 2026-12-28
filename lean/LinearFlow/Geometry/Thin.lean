module

public import LinearFlow.Def.Choice
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import DefinableGradient.CoverSection
public import DefinableGradient.GenericSmooth
public import DefinableGradient.Frontier
public import DefinableGradient.CoverExceptional

/-!
# Fibrewise facts about definable families

Definable choice without compactness, sets with empty interior, and smoothness on a dense open
set. The o-minimal facts for single sets come from the library of Do, Jentzen and Kuckuck.
-/

@[expose] public section


open Set WithLp Filter Topology
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal

noncomputable section
namespace LinearFlow

variable {S : OMinimal}

section choice
variable {X Y : Type*} [Coord X] [Coord Y]

/-- The fibre of a definable family. -/
theorem DefP.fiber {A : X × Y → Prop} (h : DefP S A) (e : X) : DefP S fun y => A (e, y) :=
  h.comp (f := fun y => (e, y)) (Dfn.prodMk (Dfn.const e) Dfn.id)

/-- Definable choice. -/
theorem exists_dfn_choice {P : X → Y → Prop} (hP : DefP S fun p : X × Y => P p.1 p.2) :
    ∃ Z : X → Y, Dfn S Z ∧ ∀ x, (∃ y, P x y) → P x (Z x) := by
  classical
  rcases Nat.eq_zero_or_pos (Coord.dim Y) with hY | hY
  · have hsub : ∀ y y' : Y, y = y' := fun y y' => toPt.injective (by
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
  let P' : Point (Coord.dim X) → Set (Point (Coord.dim Y)) := fun u =>
    {w | P (toPt.symm u) (toPt.symm w)}
  have hP' : Cover.Fibers S P' := hP
  let T : Set (Point (Coord.dim X)) := {p | ∃ y, P (toPt.symm p) y}
  have hT : S.DefSet T := DefP.exists (X := X) (Y := Y) hP
  obtain ⟨f, hf, hs⟩ := hP'.choice hX hY hT (fun u ⟨y, hy⟩ => ⟨toPt y, by
    show P (toPt.symm u) (toPt.symm (toPt y))
    rwa [Equiv.symm_apply_apply]⟩)
  refine ⟨fun x => toPt.symm (T.indicator f (toPt x)), dfn_of_coordinates ?_, fun x ⟨y, hy⟩ => ?_⟩
  · have h1 := (dfn_indicator hf).defMap (S := S) (U := univ) (Test.true_test S _)
    refine (congrArg (S.DefMap univ) (funext fun p => ?_)).mpr h1
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · have hx : toPt x ∈ T := ⟨y, by rwa [Equiv.symm_apply_apply]⟩
    show P x (toPt.symm (T.indicator f (toPt x)))
    rw [indicator_of_mem hx]
    have h2 : P (toPt.symm (toPt x)) (toPt.symm (f (toPt x))) := hs _ hx
    rwa [Equiv.symm_apply_apply] at h2

end choice

/-! ### Sets with empty interior -/

section thin
variable {m : ℕ}

theorem interior_closure_eq_empty {E : Set (Point m)} (hd : S.DefSet E) (h : interior E = ∅) :
    interior (closure E) = ∅ := by
  have := Boundary.empty_frontier_interior S m E hd
  rwa [frontier, h, sdiff_empty] at this

/-- A finite union of definable sets with empty interior has empty interior. -/
theorem thin_iUnion {ι : Type*} [Finite ι] {E : ι → Set (Point m)} (hd : ∀ i, S.DefSet (E i))
    (h : ∀ i, interior (E i) = ∅) : interior (⋃ i, E i) = ∅ := by
  have h1 : Dense (⋂ i, (closure (E i))ᶜ) :=
    dense_iInter_of_isOpen (fun i => isClosed_closure.isOpen_compl) fun i =>
      interior_eq_empty_iff_dense_compl.1 (interior_closure_eq_empty (hd i) (h i))
  rw [interior_eq_empty_iff_dense_compl]
  refine h1.mono fun x hx => ?_
  rw [mem_compl_iff, mem_iUnion]
  rintro ⟨i, hi⟩
  exact mem_iInter.1 hx i (subset_closure hi)

/-- If finitely many definable sets cover a nonempty open set, one of them has interior points in
the open set. -/
theorem exists_interior_of_cover {ι : Type*} [Finite ι] {E : ι → Set (Point m)}
    (hd : ∀ i, S.DefSet (E i)) {G : Set (Point m)} (hG : IsOpen G) (hne : G.Nonempty)
    (hc : G ⊆ ⋃ i, E i) : ∃ i, (G ∩ interior (E i)).Nonempty := by
  by_contra hcon
  push Not at hcon
  have h1 : Dense (⋂ i, (frontier (E i))ᶜ) :=
    dense_iInter_of_isOpen (fun i => isClosed_frontier.isOpen_compl) fun i =>
      interior_eq_empty_iff_dense_compl.1 (Boundary.empty_frontier_interior S m _ (hd i))
  obtain ⟨x, hx, hx'⟩ := h1.inter_open_nonempty G hG hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hx)
  have h2 : x ∉ interior (E i) := fun h => by
    have : x ∈ G ∩ interior (E i) := ⟨hx, h⟩
    rw [hcon i] at this; exact this
  exact mem_iInter.1 hx' i ⟨subset_closure hi, h2⟩

/-- Definable functions are continuously differentiable on a dense open set. -/
theorem exists_dense_smooth {f : Point m → ℝ} (hf : Dfn S f) :
    ∃ V : Set (Point m), IsOpen V ∧ Dense V ∧ ContDiffOn ℝ 1 f V := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
    exact ⟨univ, isOpen_univ, dense_univ, by rw [h]; exact contDiffOn_const⟩
  · obtain ⟨V, hV, hs⟩ := Generic.scalar_smooth hm isOpen_univ (Test.true_test S m)
      (hf.defScalar (U := univ) (Test.true_test S m)) 1
    exact ⟨V, hV.op, dense_iff_closure_eq.2 (univ_subset_iff.1 hV.dense), hs⟩

/-- The same for finitely many functions. -/
theorem exists_dense_smooth_fin {ι : Type*} [Finite ι] {f : ι → Point m → ℝ} (hf : ∀ i, Dfn S (f i)) :
    ∃ V : Set (Point m), IsOpen V ∧ Dense V ∧ ∀ i, ContDiffOn ℝ 1 (f i) V := by
  choose V hV hd hs using fun i => exists_dense_smooth (hf i)
  exact ⟨⋂ i, V i, isOpen_iInter_of_finite hV, dense_iInter_of_isOpen hV hd,
    fun i => (hs i).mono (iInter_subset _ i)⟩

end thin

end LinearFlow
