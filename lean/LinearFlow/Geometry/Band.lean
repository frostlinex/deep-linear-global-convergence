module

public import LinearFlow.Geometry.Thin
public import LinearFlow.Def.Boxes

/-!
# Families of open subsets of the line

A definable family of open subsets of `ℝ` is a finite union of families of open intervals whose
end points are definable functions of the parameter and do not belong to the open sets.
-/

@[expose] public section


open Set WithLp Filter Topology
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal
open DefinableGradient.Levels.BandCells

noncomputable section
namespace LinearFlow

variable {S : OMinimal} {Y : Type*} [Coord Y]

/-- Uniform finiteness with definable convex pieces. -/
theorem exists_convex_cover_def {P : Y × ℝ → Prop} (hP : DefP S P) :
    ∃ (N : ℕ) (C : Fin N → Y × ℝ → Prop), (∀ i, DefP S (C i)) ∧ (∀ i y, Convex ℝ {t | C i (y, t)}) ∧
      ∀ z, P z ↔ ∃ i, C i z := by
  let D : Set (Point (Coord.dim Y + 1)) := {z | P (toPt.symm z : Y × ℝ)}
  have hD : S.DefSet D := hP
  obtain ⟨G, hG, hpart, hcell⟩ := trace_partition (S := S) (ι := Empty) one_pos hD
    (f := fun i => i.elim) (fun i => i.elim)
  have : Finite G := hG
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin G
  refine ⟨N, fun i z => toPt z ∈ (e.symm i).1, fun i => ?_, fun i y => ?_, fun z => ?_⟩
  · have h1 := (hcell _ (e.symm i).2).1
    refine iff_test h1 fun p => ?_
    show p ∈ (e.symm i).1 ↔ toPt (toPt.symm p : Y × ℝ) ∈ (e.symm i).1
    rw [Equiv.apply_symm_apply]
  · exact cylinder_fiber_convex (hcell _ (e.symm i).2).2.1 (toPt y)
  · have hmem : toPt z ∈ D ↔ P z := by
      show P (toPt.symm (toPt z)) ↔ _
      rw [Equiv.symm_apply_apply]
    rw [← hmem]
    constructor
    · intro h
      obtain ⟨V, ⟨hV, hz⟩, -⟩ := hpart.2 _ h
      exact ⟨e ⟨V, hV⟩, by simpa using hz⟩
    · rintro ⟨i, hi⟩
      exact (hpart.1 _ (e.symm i).2).1 hi

/-- The component of `p` in the open set `U ⊆ ℝ`. -/
def comp (U : Set ℝ) (p : ℝ) : Set ℝ := {t | ∀ τ, min p t ≤ τ → τ ≤ max p t → τ ∈ U}

theorem comp_subset {U : Set ℝ} {p : ℝ} : comp U p ⊆ U := fun t ht => ht t (min_le_right _ _) (le_max_right _ _)

theorem self_mem_comp {U : Set ℝ} {p : ℝ} (hp : p ∈ U) : p ∈ comp U p := fun τ h1 h2 => by
  rw [min_self] at h1; rw [max_self] at h2; rwa [le_antisymm h2 h1]

theorem comp_of_between {U : Set ℝ} {p t t' : ℝ} (ht : t ∈ comp U p) (h1 : min p t ≤ t') (h2 : t' ≤ max p t) :
    t' ∈ comp U p := fun τ h3 h4 => ht τ ((le_min (min_le_left _ _) h1).trans h3)
      (h4.trans (max_le (le_max_left _ _) h2))

/-- The lower end point of a component does not belong to the open set. -/
theorem glb_notMem {U : Set ℝ} (hU : IsOpen U) {p s : ℝ} (hp : p ∈ U) (hs : IsGLB (comp U p) s) : s ∉ U := by
  intro hsU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU s hsU
  obtain ⟨t₁, ht₁, h1, h2⟩ := hs.exists_between (lt_add_of_pos_right s hε)
  have h3 : s - ε / 2 ∈ comp U p := by
    intro τ hτ1 hτ2
    by_cases h : τ < t₁
    · refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hsp : s ≤ p := hs.1 (self_mem_comp hp)
      have : min p (s - ε / 2) = s - ε / 2 := min_eq_right (by linarith)
      rw [this] at hτ1
      constructor <;> linarith
    · push Not at h
      have hsp : s ≤ p := hs.1 (self_mem_comp hp)
      have h4 : max p (s - ε / 2) = p := max_eq_left (by linarith)
      rw [h4] at hτ2
      exact ht₁ τ ((min_le_right _ _).trans h) (hτ2.trans (le_max_left _ _))
  have := hs.1 h3
  linarith

theorem lub_notMem {U : Set ℝ} (hU : IsOpen U) {p s : ℝ} (hp : p ∈ U) (hs : IsLUB (comp U p) s) : s ∉ U := by
  intro hsU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU s hsU
  obtain ⟨t₁, ht₁, h1, h2⟩ := hs.exists_between (sub_lt_self s hε)
  have hsp : p ≤ s := hs.1 (self_mem_comp hp)
  have h3 : s + ε / 2 ∈ comp U p := by
    intro τ hτ1 hτ2
    by_cases h : t₁ < τ
    · refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : max p (s + ε / 2) = s + ε / 2 := max_eq_right (by linarith)
      rw [this] at hτ2
      constructor <;> linarith
    · push Not at h
      have h4 : min p (s + ε / 2) = p := min_eq_left (by linarith)
      rw [h4] at hτ1
      exact ht₁ τ ((min_le_left _ _).trans hτ1) (h.trans (le_max_right _ _))
  have := hs.1 h3
  linarith

/-- A component is the open interval between its end points. -/
theorem mem_comp_iff {U : Set ℝ} (hU : IsOpen U) {p f g : ℝ} (hp : p ∈ U)
    (hf : BddBelow (comp U p) → IsGLB (comp U p) f) (hg : BddAbove (comp U p) → IsLUB (comp U p) g) (t : ℝ) :
    t ∈ comp U p ↔ (BddBelow (comp U p) → f < t) ∧ (BddAbove (comp U p) → t < g) := by
  constructor
  · intro ht
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact lt_of_le_of_ne ((hf h).1 ht) fun h' => glb_notMem hU hp (hf h) (h' ▸ comp_subset ht)
    · exact lt_of_le_of_ne ((hg h).1 ht) fun h' => lub_notMem hU hp (hg h) (h' ▸ comp_subset ht)
  · rintro ⟨h1, h2⟩
    rcases le_total p t with hpt | hpt
    · -- a point of the component above `t`
      obtain ⟨t₂, ht₂, h3⟩ : ∃ t₂ ∈ comp U p, t ≤ t₂ := by
        by_cases h : BddAbove (comp U p)
        · obtain ⟨t₂, ht₂, h3, -⟩ := (hg h).exists_between (h2 h)
          exact ⟨t₂, ht₂, h3.le⟩
        · obtain ⟨t₂, ht₂, h3⟩ := not_bddAbove_iff.1 h t
          exact ⟨t₂, ht₂, h3.le⟩
      exact comp_of_between ht₂ ((min_le_left _ _).trans hpt) (h3.trans (le_max_right _ _))
    · obtain ⟨t₂, ht₂, h3⟩ : ∃ t₂ ∈ comp U p, t₂ ≤ t := by
        by_cases h : BddBelow (comp U p)
        · obtain ⟨t₂, ht₂, -, h3⟩ := (hf h).exists_between (h1 h)
          exact ⟨t₂, ht₂, h3.le⟩
        · obtain ⟨t₂, ht₂, h3⟩ := not_bddBelow_iff.1 h t
          exact ⟨t₂, ht₂, h3.le⟩
      exact comp_of_between ht₂ ((min_le_right _ _).trans h3) (hpt.trans (le_max_left _ _))

/-- **Interval decomposition.** The flags `a i`, `b i` say which end points are finite. -/
theorem exists_intervals {U : Y × ℝ → Prop} (hU : DefP S U) (ho : ∀ y, IsOpen {t | U (y, t)}) :
    ∃ (ι : Type) (_ : Finite ι) (a b : ι → Prop) (D : ι → Y → Prop) (f g : ι → Y → ℝ),
      (∀ i, DefP S (D i) ∧ Dfn S (f i) ∧ Dfn S (g i)) ∧
      (∀ y t, U (y, t) ↔ ∃ i, D i y ∧ (a i → f i y < t) ∧ (b i → t < g i y)) ∧
      ∀ i y, D i y → (∃ t, (a i → f i y < t) ∧ (b i → t < g i y)) ∧
        (a i → ¬ U (y, f i y)) ∧ (b i → ¬ U (y, g i y)) := by
  classical
  obtain ⟨N, C, hC, hconv, hUC⟩ := exists_convex_cover_def hU
  -- a point in each convex piece
  choose p hp hpC using fun r => exists_dfn_choice (P := fun y t => C r (y, t)) (hC r)
  let I : Fin N → Y → Set ℝ := fun r y => comp {t | U (y, t)} (p r y)
  have hI : ∀ r, DefP S fun z : Y × ℝ => z.2 ∈ I r z.1 := fun r => by
    refine DefP.forall (P := fun (z : Y × ℝ) (τ : ℝ) =>
      min (p r z.1) z.2 ≤ τ → τ ≤ max (p r z.1) z.2 → U (z.1, τ)) ?_
    have := hp r
    refine (DefP.le (by fun_prop) (by fun_prop)).imp ((DefP.le (by fun_prop) (by fun_prop)).imp ?_)
    exact hU.comp (f := fun q : (Y × ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop)
  have hbelow : ∀ r, DefP S fun y => BddBelow (I r y) := fun r => by
    refine DefP.exists (P := fun (y : Y) (s : ℝ) => ∀ ⦃t : ℝ⦄, t ∈ I r y → s ≤ t) ?_
    refine DefP.forall (P := fun (z : Y × ℝ) (t : ℝ) => t ∈ I r z.1 → z.2 ≤ t) ?_
    exact ((hI r).comp (f := fun q : (Y × ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop)).imp
      (DefP.le (by fun_prop) (by fun_prop))
  have habove : ∀ r, DefP S fun y => BddAbove (I r y) := fun r => by
    refine DefP.exists (P := fun (y : Y) (s : ℝ) => ∀ ⦃t : ℝ⦄, t ∈ I r y → t ≤ s) ?_
    refine DefP.forall (P := fun (z : Y × ℝ) (t : ℝ) => t ∈ I r z.1 → t ≤ z.2) ?_
    exact ((hI r).comp (f := fun q : (Y × ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop)).imp
      (DefP.le (by fun_prop) (by fun_prop))
  have hglb : ∀ r, DefP S fun z : Y × ℝ => IsGLB (I r z.1) z.2 := fun r => by
    have h1 : DefP S fun z : Y × ℝ => ∀ t : ℝ, t ∈ I r z.1 → z.2 ≤ t :=
      DefP.forall (P := fun (z : Y × ℝ) (t : ℝ) => t ∈ I r z.1 → z.2 ≤ t)
        (((hI r).comp (f := fun q : (Y × ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop)).imp
          (DefP.le (by fun_prop) (by fun_prop)))
    have h2 : DefP S fun z : Y × ℝ => ∀ s : ℝ, (∀ t : ℝ, t ∈ I r z.1 → s ≤ t) → s ≤ z.2 :=
      DefP.forall (P := fun (z : Y × ℝ) (s : ℝ) => (∀ t : ℝ, t ∈ I r z.1 → s ≤ t) → s ≤ z.2)
        ((h1.comp (f := fun q : (Y × ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop)).imp
          (DefP.le (by fun_prop) (by fun_prop)))
    exact h1.and h2
  have hlub : ∀ r, DefP S fun z : Y × ℝ => IsLUB (I r z.1) z.2 := fun r => by
    have h1 : DefP S fun z : Y × ℝ => ∀ t : ℝ, t ∈ I r z.1 → t ≤ z.2 :=
      DefP.forall (P := fun (z : Y × ℝ) (t : ℝ) => t ∈ I r z.1 → t ≤ z.2)
        (((hI r).comp (f := fun q : (Y × ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop)).imp
          (DefP.le (by fun_prop) (by fun_prop)))
    have h2 : DefP S fun z : Y × ℝ => ∀ s : ℝ, (∀ t : ℝ, t ∈ I r z.1 → t ≤ s) → z.2 ≤ s :=
      DefP.forall (P := fun (z : Y × ℝ) (s : ℝ) => (∀ t : ℝ, t ∈ I r z.1 → t ≤ s) → z.2 ≤ s)
        ((h1.comp (f := fun q : (Y × ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop)).imp
          (DefP.le (by fun_prop) (by fun_prop)))
    exact h1.and h2
  choose f hf hfI using fun r => exists_dfn_choice (P := fun y s => IsGLB (I r y) s) (hglb r)
  choose g hg hgI using fun r => exists_dfn_choice (P := fun y s => IsLUB (I r y) s) (hlub r)
  have hne : ∀ r, DefP S fun y => ∃ t : ℝ, C r (y, t) := fun r =>
    DefP.exists (P := fun (y : Y) (t : ℝ) => C r (y, t)) (hC r)
  have hpU : ∀ r y, (∃ t, C r (y, t)) → p r y ∈ {t | U (y, t)} := fun r y h =>
    (hUC (y, p r y)).2 ⟨r, hpC r y h⟩
  have hIne : ∀ r y, (∃ t, C r (y, t)) → (I r y).Nonempty := fun r y h => ⟨p r y, self_mem_comp (hpU r y h)⟩
  have hF : ∀ r y, (∃ t, C r (y, t)) → BddBelow (I r y) → IsGLB (I r y) (f r y) := fun r y h h' =>
    hfI r y ⟨_, isGLB_csInf (hIne r y h) h'⟩
  have hG : ∀ r y, (∃ t, C r (y, t)) → BddAbove (I r y) → IsLUB (I r y) (g r y) := fun r y h h' =>
    hgI r y ⟨_, isLUB_csSup (hIne r y h) h'⟩
  have hmem : ∀ r y, (∃ t, C r (y, t)) → ∀ t, t ∈ I r y ↔
      (BddBelow (I r y) → f r y < t) ∧ (BddAbove (I r y) → t < g r y) := fun r y h =>
    mem_comp_iff (ho y) (hpU r y h) (hF r y h) (hG r y h)
  refine ⟨Fin N × Bool × Bool, inferInstance, fun i => i.2.1 = true, fun i => i.2.2 = true,
    fun i y => (∃ t, C i.1 (y, t)) ∧ (BddBelow (I i.1 y) ↔ i.2.1 = true) ∧ (BddAbove (I i.1 y) ↔ i.2.2 = true),
    fun i => f i.1, fun i => g i.1, fun i => ⟨(hne _).and (((hbelow _).iff (DefP.const S _)).and
      ((habove _).iff (DefP.const S _))), hf _, hg _⟩, fun y t => ?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨r, hr⟩ := (hUC _).1 h
      refine ⟨(r, decide (BddBelow (I r y)), decide (BddAbove (I r y))),
        ⟨⟨t, hr⟩, by simp, by simp⟩, ?_⟩
      have h1 : t ∈ I r y := by
        intro τ h1 h2
        refine (hUC (y, τ)).2 ⟨r, ?_⟩
        exact (hconv r y).ordConnected.uIcc_subset (hpC r y ⟨t, hr⟩) hr ⟨h1, h2⟩
      have h2 := (hmem r y ⟨t, hr⟩ t).1 h1
      simpa using h2
    · rintro ⟨⟨r, a, b⟩, ⟨h1, h2, h3⟩, h4, h5⟩
      exact comp_subset ((hmem r y h1 t).2 ⟨fun h => h4 (h2.1 h), fun h => h5 (h3.1 h)⟩)
  · rintro ⟨r, a, b⟩ y ⟨h1, h2, h3⟩
    refine ⟨?_, fun ha => glb_notMem (ho y) (hpU r y h1) (hF r y h1 (h2.2 ha)),
      fun hb => lub_notMem (ho y) (hpU r y h1) (hG r y h1 (h3.2 hb))⟩
    obtain ⟨t, ht⟩ := hIne r y h1
    have h4 := (hmem r y h1 t).1 ht
    exact ⟨t, fun ha => h4.1 (h2.2 ha), fun hb => h4.2 (h3.2 hb)⟩

end LinearFlow
