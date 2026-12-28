module

public import LinearFlow.Geometry.LowerPart

/-!
# Lemma 3.1

In every o-minimal structure a definable family of subsets of `ℝʲ` is a finite union of definable
families whose fibres are `δ`-controlled.
-/

@[expose] public section


open Set WithLp Filter Topology
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal

noncomputable section
namespace LinearFlow

variable {S : OMinimal}

theorem ctrlCover_zero : CtrlCover S (Point 0) := by
  intro X _ A hA δ hδ
  exact ⟨Unit, inferInstance, fun _ => A, fun _ => ⟨hA, fun e => ctrl_of_subsingleton fun x _ y _ =>
    Subsingleton.elim x y⟩, fun z => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩⟩

theorem ctrlCover_one : CtrlCover S (Point 1) := by
  intro X _ A hA δ hδ
  obtain ⟨N, C, hC, hconv, hAC⟩ := exists_convex_cover_def (Y := X) (P := fun z => A (z.1, singletonCoord z.2))
    (hA.comp (f := fun z : X × ℝ => (z.1, singletonCoord z.2)) (Dfn.prodMk Dfn.fst (Dfn.point fun _ => Dfn.snd)))
  have hs : ∀ x : Point 1, singletonCoord (x 0) = x := fun x => by
    ext i; rw [Fin.fin_one_eq_zero i]; rfl
  refine ⟨Fin N, inferInstance, fun i z => C i (z.1, z.2 0), fun i => ⟨?_, fun e => ?_⟩, fun z => ?_⟩
  · exact (hC i).comp (f := fun z : X × Point 1 => (z.1, z.2 0)) (by fun_prop)
  · refine ctrl_of_convex hδ.le ?_
    have := (hconv i e).linear_preimage ((EuclideanSpace.proj (0 : Fin 1) : Point 1 →L[ℝ] ℝ) : Point 1 →ₗ[ℝ] ℝ)
    exact this
  · have := hAC (z.1, z.2 0)
    rwa [hs] at this

/-- The open part, in every dimension. -/
theorem openCtrl_point {n : ℕ} (h : ∀ m < n, CtrlCover S (Point m)) : OpenCtrl S (Point n) := by
  match n, h with
  | 0, _ =>
    intro X _ U hU _ δ hδ
    obtain ⟨ι, _, Q, hQ, hUQ⟩ := ctrlCover_zero (S := S) X U hU δ hδ
    refine ⟨ι, inferInstance, Q, fun i => ⟨(hQ i).1, (hQ i).2, fun z hz => (hUQ z).2 ⟨i, hz⟩⟩, fun e => ?_⟩
    rw [show {x | U (e, x) ∧ ¬ ∃ i, Q i (e, x)} = ∅ by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; exact h2 ((hUQ _).1 h1), interior_empty]
  | 1, _ =>
    intro X _ U hU _ δ hδ
    obtain ⟨ι, _, Q, hQ, hUQ⟩ := ctrlCover_one (S := S) X U hU δ hδ
    refine ⟨ι, inferInstance, Q, fun i => ⟨(hQ i).1, (hQ i).2, fun z hz => (hUQ z).2 ⟨i, hz⟩⟩, fun e => ?_⟩
    rw [show {x | U (e, x) ∧ ¬ ∃ i, Q i (e, x)} = ∅ by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; exact h2 ((hUQ _).1 h1), interior_empty]
  | n + 2, h =>
    exact (openCtrl_succ (Nat.succ_le_succ (Nat.zero_le n)) (h (n + 1) (Nat.lt_succ_self _))).transfer
      (splitL (n + 1)) (dfn_splitL (n + 1)).1 (dfn_splitL (n + 1)).2

/-- Families whose fibres have dimension at most `k < j`. -/
theorem lower_all {j : ℕ} (h : ∀ m < j, CtrlCover S (Point m)) {X : Type} [Coord X] {δ : ℝ} (hδ : 0 < δ) :
    ∀ k < j, ∀ A : X × Point j → Prop, DefP S A → (∀ e, dimension {x | A (e, x)} ≤ (k : EReal)) →
      ∃ (ι : Type) (_ : Finite ι) (Q : ι → X × Point j → Prop),
        (∀ i, DefP S (Q i) ∧ ∀ e, PathCtrl δ {x | Q i (e, x)}) ∧ ∀ z, A z ↔ ∃ i, Q i z := by
  intro k
  induction k with
  | zero =>
    intro hk A hA hdim
    obtain ⟨ι, _, Q, hQ, hp⟩ := lower_step hk.le (h 0 hk) hA hdim hδ
    refine ⟨ι, inferInstance, Q, fun i => ⟨(hQ i).1, (hQ i).2.1⟩, fun z => ⟨fun hz => ?_, fun ⟨i, hi⟩ =>
      (hQ i).2.2 z hi⟩⟩
    by_contra hcon
    -- a point is a patch of dimension zero
    refine hp z.1 ⟨univ, fun _ => z.2, isOpen_univ, univ_nonempty, contDiffOn_const, fun _ _ => ⟨hz, hcon⟩,
      fun _ _ => Function.injective_of_subsingleton _⟩
  | succ k ih =>
    intro hk A hA hdim
    obtain ⟨ι, _, Q, hQ, hp⟩ := lower_step hk.le (h (k + 1) hk) hA hdim hδ
    have hR : DefP S fun z : X × Point j => A z ∧ ¬ ∃ i, Q i z :=
      hA.and (DefP.exists_fin fun i => (hQ i).1).not
    obtain ⟨ι', _, Q', hQ', hRQ⟩ := ih (by omega) _ hR fun e =>
      KP.drop_of_no_patch (E := {x | A (e, x)}) (hR.fiber e) (fun x hx => hx.1) (hdim e) (hp e)
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim Q Q', ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
    · rintro (i | i)
      · exact ⟨(hQ i).1, (hQ i).2.1⟩
      · exact hQ' i
    · by_cases h1 : ∃ i, Q i z
      · obtain ⟨i, hi⟩ := h1; exact ⟨Sum.inl i, hi⟩
      · obtain ⟨i, hi⟩ := (hRQ z).1 ⟨hz, h1⟩; exact ⟨Sum.inr i, hi⟩
    · rintro ⟨i | i, hi⟩
      · exact (hQ i).2.2 z hi
      · exact ((hRQ z).2 ⟨i, hi⟩).1

/-- **Lemma 3.1**, with a finite cover, for every o-minimal structure. -/
theorem ctrlCover (S : OMinimal) (j : ℕ) : CtrlCover S (Point j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ctrlCover_zero
    intro X _ A hA δ hδ
    -- the interior
    have hU : DefP S fun z : X × Point j => z.2 ∈ interior {x | A (z.1, x)} := hA.fiberInterior
    obtain ⟨ι, _, Q, hQ, hthin⟩ := openCtrl_point ih X _ hU
      (fun e => (isOpen_interior : IsOpen (interior {x | A (e, x)}))) δ hδ
    -- the rest has smaller dimension
    have hR : DefP S fun z : X × Point j => A z ∧ ¬ ∃ i, Q i z :=
      hA.and (DefP.exists_fin fun i => (hQ i).1).not
    have hRthin : ∀ e, interior {x | A (e, x) ∧ ¬ ∃ i, Q i (e, x)} = ∅ := by
      intro e
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have h1 : x ∈ interior {x | x ∈ interior {x | A (e, x)} ∧ ¬ ∃ i, Q i (e, x)} := by
        refine interior_maximal ?_ isOpen_interior hx
        intro y hy
        have h2 : {x | A (e, x) ∧ ¬ ∃ i, Q i (e, x)} ⊆ {x | A (e, x)} := fun z hz => hz.1
        exact ⟨interior_mono h2 hy, (interior_subset hy).2⟩
      rw [hthin e] at h1; exact h1
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hdim : ∀ e, dimension {x | A (e, x) ∧ ¬ ∃ i, Q i (e, x)} ≤ (m : EReal) := by
      intro e
      apply sSup_le
      rintro _ ⟨k, i, rfl, hi⟩
      have hk : (k : EReal) ≤ dimension {x | A (e, x) ∧ ¬ ∃ i, Q i (e, x)} := le_sSup ⟨k, i, rfl, hi⟩
      have hk' : k < m + 1 := by
        exact_mod_cast hk.trans_lt (Boundary.small_of_interior _ (hRthin e))
      exact_mod_cast Nat.le_of_lt_succ hk'
    obtain ⟨ι', _, Q', hQ', hRQ⟩ := lower_all ih hδ m (Nat.lt_succ_self m) _ hR hdim
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim Q Q', ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
    · rintro (i | i)
      · exact ⟨(hQ i).1, (hQ i).2.1⟩
      · exact hQ' i
    · by_cases h1 : ∃ i, Q i z
      · obtain ⟨i, hi⟩ := h1; exact ⟨Sum.inl i, hi⟩
      · obtain ⟨i, hi⟩ := (hRQ z).1 ⟨hz, h1⟩; exact ⟨Sum.inr i, hi⟩
    · rintro ⟨i | i, hi⟩
      · have h2 : z.2 ∈ interior {x | A (z.1, x)} := (hQ i).2.2 z hi
        exact interior_subset (s := {x | A (z.1, x)}) h2
      · exact ((hRQ z).2 ⟨i, hi⟩).1


end LinearFlow
