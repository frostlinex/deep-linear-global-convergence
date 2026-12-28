module

public import LinearFlow.Def.Deriv
public import DefinableGradient.BandCellsRefine
public import DefinableGradient.BandCellsPositions
public import Mathlib.Combinatorics.Pigeonhole

/-!
# Lemma 3.2: monochromatic boxes

Uniform finiteness on the line comes from DJK's cylindrical decomposition.
-/

@[expose] public section


open Set WithLp Filter Topology
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal
open DefinableGradient.Levels.BandCells DefinableGradient.ScalarCounts

noncomputable section
namespace LinearFlow

variable {S : OMinimal}

/-- The fibre of a cylindrical cell over a point of the base space is convex. -/
theorem cylinder_fiber_convex {d : ℕ} {W : Set (Point (d + 1))} (hW : Cylinder S W) (x : Point d) :
    Convex ℝ {t : ℝ | concatenate x (singletonCoord t) ∈ W} := by
  have hlast : ∀ t : ℝ, concatenate x (singletonCoord t) (Fin.last d) = t := fun t =>
    Fin.append_right _ _ (0 : Fin 1)
  apply OrdConnected.convex
  constructor
  intro s hs t ht u hu
  cases hW with
  | sectionCell base hd hsm ho j =>
    have h1 := (in_section.1 hs)
    have h2 := (in_section.1 ht)
    rw [fstCoord_concat, hlast] at h1 h2
    have h3 : u = s := le_antisymm (by linarith [hu.2, h1.2, h2.2]) hu.1
    rw [h3]; exact hs
  | stripCell base hd hsm ho k =>
    have h1 := (in_strip.1 hs)
    have h2 := (in_strip.1 ht)
    rw [fstCoord_concat, hlast] at h1 h2
    refine in_strip.2 ?_
    rw [fstCoord_concat, hlast]
    exact ⟨h1.1, fun i hi => (h1.2.1 i hi).trans_le hu.1, fun i hi => hu.2.trans_lt (h2.2.2 i hi)⟩

/-- Among `2 N + 1` consecutive intervals that are covered by `N` convex sets, one is
contained in one of the sets. -/
theorem exists_interval_in_convex {N : ℕ} (C : Fin N → Set ℝ) (hC : ∀ i, Convex ℝ (C i))
    (I : Fin (2 * N + 1) → Set ℝ) (hne : ∀ l, (I l).Nonempty)
    (hord : ∀ l l', l < l' → ∀ s ∈ I l, ∀ t ∈ I l', s < t)
    (hcov : ∀ l, I l ⊆ ⋃ i, C i) : ∃ l i, I l ⊆ C i := by
  classical
  by_contra hcon
  push Not at hcon
  choose p hp using hne
  have h1 : ∀ l, ∃ i, p l ∈ C i := fun l => mem_iUnion.1 (hcov l (hp l))
  choose f hf using h1
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := f)
    (s := Finset.univ) (t := Finset.univ) (n := 2) (fun _ _ => Finset.mem_univ _) (by simp; omega)
  let T := Finset.univ.filter fun l => f l = i
  have hT : 2 < T.card := hi
  have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
  have h2 : ((T.erase (T.min' hTne)).erase (T.max' hTne)).Nonempty := by
    apply Finset.card_pos.1
    have h3 := Finset.pred_card_le_card_erase (s := T) (a := T.min' hTne)
    have h4 := Finset.pred_card_le_card_erase (s := T.erase (T.min' hTne)) (a := T.max' hTne)
    omega
  obtain ⟨l, hl⟩ := h2
  rw [Finset.mem_erase, Finset.mem_erase] at hl
  obtain ⟨hl1, hl2, hlT⟩ := hl
  have h3 : T.min' hTne < l := lt_of_le_of_ne (T.min'_le l hlT) (Ne.symm hl2)
  have h4 : l < T.max' hTne := lt_of_le_of_ne (T.le_max' l hlT) hl1
  have h5 : p (T.min' hTne) ∈ C i := by
    have := (Finset.mem_filter.1 (T.min'_mem hTne)).2
    rw [← this]; exact hf _
  have h6 : p (T.max' hTne) ∈ C i := by
    have := (Finset.mem_filter.1 (T.max'_mem hTne)).2
    rw [← this]; exact hf _
  refine hcon l i fun t ht => ?_
  exact (hC i).ordConnected.out h5 h6
    ⟨(hord _ _ h3 _ (hp _) t ht).le, (hord _ _ h4 t ht _ (hp _)).le⟩

/-- Uniform finiteness: the fibres of a definable subset of `X × ℝ` are unions of a bounded
number of convex sets. -/
theorem exists_convex_cover {X : Type*} [Coord X] {P : X → ℝ → Prop}
    (hP : DefP S fun p : X × ℝ => P p.1 p.2) :
    ∃ (N : ℕ) (C : Fin N → X → Set ℝ), (∀ i x, Convex ℝ (C i x)) ∧
      ∀ x t, P x t ↔ ∃ i, t ∈ C i x := by
  let D : Set (Point (Coord.dim X + 1)) := {z | P (toPt.symm (fstCoord _ 1 z)) (last _ 1 z 0)}
  have hD : S.DefSet D := hP
  obtain ⟨G, hG, hpart, hcell⟩ := trace_partition (S := S) (ι := Empty) one_pos hD
    (f := fun i => i.elim) (fun i => i.elim)
  have : Finite G := hG
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin G
  refine ⟨N, fun i x => {t | concatenate (toPt x) (singletonCoord t) ∈ (e.symm i).1},
    fun i x => cylinder_fiber_convex (hcell _ (e.symm i).2).2.1 _, fun x t => ?_⟩
  have hmem : concatenate (toPt x) (singletonCoord t) ∈ D ↔ P x t := by
    show P (toPt.symm (fstCoord _ 1 _)) (last _ 1 _ 0) ↔ _
    rw [fstCoord_concat, last_concat, Equiv.symm_apply_apply]
    exact Iff.rfl
  rw [← hmem]
  constructor
  · intro h
    obtain ⟨V, ⟨hV, hz⟩, -⟩ := hpart.2 _ h
    exact ⟨e ⟨V, hV⟩, by simpa using hz⟩
  · rintro ⟨i, hi⟩
    exact (hpart.1 _ (e.symm i).2).1 hi

/-- The `l`-th of `M` equal subintervals of `(1,2)`. -/
def cell (M : ℕ) (l : ℕ) : ℚ × ℚ := (1 + l / M, 1 + (l + 1) / M)

/-- The case `m = 1` of Lemma 3.2, with parameters. -/
theorem exists_monochromatic_interval {X κ : Type*} [Coord X] [Finite κ] {P : κ → X → ℝ → Prop}
    (hP : ∀ k, DefP S fun p : X × ℝ => P k p.1 p.2) :
    ∃ M : ℕ, 0 < M ∧ ∀ x, (∀ t ∈ Ioo (1:ℝ) 2, ∃ k, P k x t) →
      ∃ l < M, ∃ k, ∀ t : ℝ, ((cell M l).1 : ℝ) < t → t < ((cell M l).2 : ℝ) → P k x t := by
  classical
  have := Fintype.ofFinite κ
  choose N C hC hPC using fun k => exists_convex_cover (hP k)
  let ι := Σ k, Fin (N k)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let N₀ := Fintype.card ι
  refine ⟨2 * N₀ + 1, by omega, fun x hx => ?_⟩
  have hM : (0:ℝ) < ((2 * N₀ + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨l, i, hli⟩ := exists_interval_in_convex (N := N₀)
    (fun i => C (e.symm i).1 (e.symm i).2 x) (fun i => hC _ _ _)
    (fun l => Ioo ((cell (2 * N₀ + 1) l).1 : ℝ) ((cell (2 * N₀ + 1) l).2 : ℝ))
    (fun l => by
      rw [nonempty_Ioo]
      simp only [cell]; push_cast
      have : (0:ℝ) < 2 * N₀ + 1 := by positivity
      gcongr; linarith)
    (fun l l' h s hs t ht => by
      have h1 : (((cell (2 * N₀ + 1) l).2 : ℚ) : ℝ) ≤ ((cell (2 * N₀ + 1) l').1 : ℚ) := by
        simp only [cell]; push_cast
        have h2 : ((l : ℕ) : ℝ) + 1 ≤ (l' : ℕ) := by exact_mod_cast h
        gcongr
      exact hs.2.trans_le (h1.trans ht.1.le))
    (fun l t ht => by
      have h1 : t ∈ Ioo (1:ℝ) 2 := by
        have h2 := ht.1; have h3 := ht.2
        simp only [cell] at h2 h3; push_cast at h2 h3
        have h5 : (0:ℝ) < 2 * N₀ + 1 := by positivity
        have h4 : ((l : ℕ) : ℝ) + 1 ≤ 2 * N₀ + 1 := by exact_mod_cast l.isLt
        have h6 : (0:ℝ) ≤ ((l : ℕ) : ℝ) / (2 * N₀ + 1) := by positivity
        have h7 : (((l : ℕ) : ℝ) + 1) / (2 * N₀ + 1) ≤ 1 := (div_le_one h5).2 h4
        exact ⟨by linarith, by linarith⟩
      obtain ⟨k, hk⟩ := hx t h1
      obtain ⟨i, hi⟩ := (hPC k x t).1 hk
      exact mem_iUnion.2 ⟨e ⟨k, i⟩, by rw [Equiv.symm_apply_apply]; exact hi⟩)
  exact ⟨l, l.isLt, (e.symm i).1, fun t h1 h2 => (hPC _ x t).2 ⟨_, hli ⟨h1, h2⟩⟩⟩

/-- Membership in an open box with rational endpoints. -/
def InBox {m : ℕ} (b : Fin m → ℚ × ℚ) (v : Fin m → ℝ) : Prop :=
  ∀ i, ((b i).1 : ℝ) < v i ∧ v i < ((b i).2 : ℝ)

/-- A nonempty open box in `(1,2)^m` with rational endpoints. -/
def GoodBox {m : ℕ} (b : Fin m → ℚ × ℚ) : Prop := ∀ i, 1 ≤ (b i).1 ∧ (b i).1 < (b i).2 ∧ (b i).2 ≤ 2

/-- **Lemma 3.2.** For a definable family of colorings of `(1,2)^m` with finitely many colors
there is a finite list of rational boxes such that each coloring has a monochromatic box in
the list. -/
theorem exists_monochromatic_box {X : Type*} [Coord X] (m : ℕ) :
    ∀ {κ : Type} [Finite κ] {P : κ → X → (Fin m → ℝ) → Prop},
      (∀ k, DefP S fun p : X × (Fin m → ℝ) => P k p.1 p.2) →
      ∃ 𝓑 : Finset (Fin m → ℚ × ℚ), (∀ b ∈ 𝓑, GoodBox b) ∧
        ∀ x, (∀ v, (∀ i, v i ∈ Ioo (1:ℝ) 2) → ∃ k, P k x v) →
          ∃ b ∈ 𝓑, ∃ k, ∀ v, InBox b v → P k x v := by
  classical
  induction m with
  | zero =>
    intro κ _ P _
    refine ⟨{fun i => i.elim0}, fun b _ i => i.elim0, fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := hx (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨_, Finset.mem_singleton_self _, k, fun v _ => by
      rwa [Subsingleton.elim v (fun i => i.elim0)]⟩
  | succ m ih =>
    intro κ _ P hP
    have hcons : Dfn S fun p : (X × (Fin m → ℝ)) × ℝ =>
        ((p.1.1, Fin.cons p.2 p.1.2) : X × (Fin (m + 1) → ℝ)) := by
      refine Dfn.prodMk (by fun_prop) (Dfn.pi fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using (Dfn.snd : Dfn S fun p : (X × (Fin m → ℝ)) × ℝ => p.2)
      · have : Dfn S fun p : (X × (Fin m → ℝ)) × ℝ => p.1.2 j := by fun_prop
        simpa using this
    have hP' : ∀ k, DefP S fun p : (X × (Fin m → ℝ)) × ℝ => P k p.1.1 (Fin.cons p.2 p.1.2) :=
      fun k => (hP k).comp hcons
    obtain ⟨M, hM, hmono⟩ := exists_monochromatic_interval (X := X × (Fin m → ℝ))
      (P := fun k p t => P k p.1 (Fin.cons t p.2)) hP'
    let Q : Fin M × κ → X → (Fin m → ℝ) → Prop := fun lk x v =>
      ∀ t : ℝ, ((cell M lk.1).1 : ℝ) < t → t < ((cell M lk.1).2 : ℝ) → P lk.2 x (Fin.cons t v)
    have hQ : ∀ lk, DefP S fun p : X × (Fin m → ℝ) => Q lk p.1 p.2 := fun lk =>
      DefP.forall (DefP.imp (DefP.lt (by fun_prop) (by fun_prop))
        (DefP.imp (DefP.lt (by fun_prop) (by fun_prop)) (hP' lk.2)))
    obtain ⟨𝓑, hgood, h𝓑⟩ := ih hQ
    refine ⟨(Finset.univ ×ˢ 𝓑).image fun lb : Fin M × (Fin m → ℚ × ℚ) =>
      (Fin.cons (cell M lb.1) lb.2 : Fin (m + 1) → ℚ × ℚ), ?_, fun x hx => ?_⟩
    · intro b hb
      obtain ⟨⟨l, b'⟩, hlb, rfl⟩ := Finset.mem_image.1 hb
      have hb' := hgood b' (Finset.mem_product.1 hlb).2
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero, cell]
        have h5 : (0:ℚ) < M := by exact_mod_cast hM
        have h4 : ((l : ℕ) : ℚ) + 1 ≤ M := by exact_mod_cast l.isLt
        have h6 : (0:ℚ) ≤ ((l : ℕ) : ℚ) / M := by positivity
        have h7 : (((l : ℕ) : ℚ) + 1) / M ≤ 1 := (div_le_one h5).2 h4
        refine ⟨by linarith, ?_, by linarith⟩
        gcongr; linarith
      · simpa using hb' j
    · obtain ⟨b, hb, ⟨l, k⟩, hbk⟩ := h𝓑 x fun v hv => by
        obtain ⟨l, hl, k, hk⟩ := hmono (x, v) fun t ht => hx (Fin.cons t v) fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using ht
          · simpa using hv j
        exact ⟨(⟨l, hl⟩, k), hk⟩
      refine ⟨_, Finset.mem_image.2 ⟨(l, b), Finset.mem_product.2 ⟨Finset.mem_univ _, hb⟩, rfl⟩,
        k, fun v hv => ?_⟩
      have h1 := hbk (Fin.tail v) (fun i => by simpa [Fin.tail] using hv i.succ) (v 0)
        (by simpa using (hv 0).1) (by simpa using (hv 0).2)
      simpa using h1

end LinearFlow
