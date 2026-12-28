module

public import LinearFlow.Geometry.Band
public import LinearFlow.Geometry.Transversal

/-!
# Open families with a transversal direction

Every definable family of open sets is, up to sets with empty interior, a finite union of definable
families of open sets each of which has a direction that is transversal to the frontiers of all
its members, with one constant. The directions can be prescribed to lie in a given open set. The
argument is the one of Kurdyka and Parusiński in the form used by Do, Jentzen and Kuckuck, with
parameters.
-/

@[expose] public section


open Set WithLp Filter Topology
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal

noncomputable section
namespace LinearFlow

variable {S : OMinimal}

section tools
variable {X : Type*} [Coord X] {n : ℕ}

/-- "For all `y` near `x`" is definable. -/
theorem DefP.eventually {P : X → Point n → Point n → Prop}
    (h : DefP S fun z : (X × Point n) × Point n => P z.1.1 z.1.2 z.2) :
    DefP S fun z : X × Point n => ∀ᶠ y in 𝓝 z.2, P z.1 z.2 y := by
  have h1 : DefP S fun z : X × Point n => ∃ r : ℝ, 0 < r ∧ ∀ y : Point n, ‖y - z.2‖ < r → P z.1 z.2 y := by
    refine DefP.exists (P := fun (z : X × Point n) (r : ℝ) =>
      0 < r ∧ ∀ y : Point n, ‖y - z.2‖ < r → P z.1 z.2 y) ((DefP.lt (by fun_prop) (by fun_prop)).and ?_)
    refine DefP.forall (P := fun (z : (X × Point n) × ℝ) (y : Point n) => ‖y - z.1.2‖ < z.2 → P z.1.1 z.1.2 y) ?_
    refine (DefP.lt (by fun_prop) (by fun_prop)).imp ?_
    exact h.comp (f := fun q : ((X × Point n) × ℝ) × Point n => ((q.1.1.1, q.1.1.2), q.2)) (by fun_prop)
  refine h1.congr fun z => ?_
  rw [Metric.eventually_nhds_iff]
  constructor
  · rintro ⟨r, hr, H⟩; exact ⟨r, hr, fun y hy => H y (by rwa [dist_eq_norm] at hy)⟩
  · rintro ⟨r, hr, H⟩; exact ⟨r, hr, fun y hy => H (by rwa [dist_eq_norm])⟩

/-- Fibrewise interiors are definable. -/
theorem DefP.fiberInterior {A : X × Point n → Prop} (h : DefP S A) :
    DefP S fun z : X × Point n => z.2 ∈ interior {x | A (z.1, x)} := by
  have h1 := DefP.eventually (P := fun (e : X) (_ y : Point n) => A (e, y))
    (h.comp (f := fun q : (X × Point n) × Point n => (q.1.1, q.2)) (by fun_prop))
  exact h1.congr fun z => by rw [mem_interior_iff_mem_nhds]; rfl

/-- `h` satisfies a Lipschitz estimate at the point `x`. -/
def LipAt {V : Type*} [NormedAddCommGroup V] (h : V → ℝ) (x : V) : Prop :=
  ∃ C : ℝ, ∀ᶠ y in 𝓝 x, |h y - h x| ≤ C * ‖y - x‖

theorem LipAt.continuousAt {V : Type*} [NormedAddCommGroup V] {h : V → ℝ} {x : V} (H : LipAt h x) :
    ContinuousAt h x := by
  obtain ⟨C, hC⟩ := H
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun y => C * ‖y - x‖) (𝓝 x) (𝓝 0) := by
    have : ContinuousAt (fun y => C * ‖y - x‖) x := by fun_prop
    simpa using this.tendsto
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hC h1

theorem lipAt_of_differentiableAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {h : V → ℝ} {x : V}
    (H : DifferentiableAt ℝ h x) : LipAt h x := by
  obtain ⟨C, hC⟩ := H.hasFDerivAt.isBigO_sub.bound
  exact ⟨C, hC⟩

theorem DefP.lipAt {f : X × Point n → ℝ} (hf : Dfn S f) :
    DefP S fun z : X × Point n => LipAt (fun x => f (z.1, x)) z.2 := by
  refine DefP.exists (P := fun (z : X × Point n) (C : ℝ) =>
    ∀ᶠ y in 𝓝 z.2, |f (z.1, y) - f (z.1, z.2)| ≤ C * ‖y - z.2‖) ?_
  have h1 := DefP.eventually (S := S) (X := X × ℝ) (n := n)
    (P := fun (e : X × ℝ) (x y : Point n) => |f (e.1, y) - f (e.1, x)| ≤ e.2 * ‖y - x‖)
    (DefP.le (by fun_prop) (by fun_prop))
  exact h1.comp (f := fun q : (X × Point n) × ℝ => ((q.1.1, q.2), q.1.2)) (by fun_prop)

theorem DefP.tr_ball {f : X × Point n → ℝ} (hf : Dfn S f) (K : ℝ) (c : Point n × ℝ) (ρ : ℝ) :
    DefP S fun z : X × Point n => ∀ v ∈ Metric.ball c ρ, Tr v K (fun x => f (z.1, x)) z.2 := by
  have h0 : DefP S fun q : ((X × (Point n × ℝ)) × Point n) × Point n => ∀ s : ℝ,
      ‖(q.2 - q.1.2, f (q.1.1.1, q.2) - f (q.1.1.1, q.1.2))‖ ≤
        K * ‖(q.2 - q.1.2, f (q.1.1.1, q.2) - f (q.1.1.1, q.1.2)) - s • q.1.1.2‖ := by
    refine DefP.forall (P := fun (q : ((X × (Point n × ℝ)) × Point n) × Point n) (s : ℝ) =>
      ‖(q.2 - q.1.2, f (q.1.1.1, q.2) - f (q.1.1.1, q.1.2))‖ ≤
        K * ‖(q.2 - q.1.2, f (q.1.1.1, q.2) - f (q.1.1.1, q.1.2)) - s • q.1.1.2‖) ?_
    have h1 : DefP S fun r : (((X × (Point n × ℝ)) × Point n) × Point n) × ℝ =>
        max ‖r.1.2 - r.1.1.2‖ |f (r.1.1.1.1, r.1.2) - f (r.1.1.1.1, r.1.1.2)| ≤
          K * max ‖r.1.2 - r.1.1.2 - r.2 • r.1.1.1.2.1‖
            |f (r.1.1.1.1, r.1.2) - f (r.1.1.1.1, r.1.1.2) - r.2 * r.1.1.1.2.2| :=
      DefP.le (by fun_prop) (by fun_prop)
    exact h1.congr fun r => Iff.rfl
  have h2 := DefP.eventually (S := S) (X := X × (Point n × ℝ)) (n := n)
    (P := fun (e : X × (Point n × ℝ)) (x y : Point n) => ∀ s : ℝ,
      ‖(y - x, f (e.1, y) - f (e.1, x))‖ ≤ K * ‖(y - x, f (e.1, y) - f (e.1, x)) - s • e.2‖) h0
  refine DefP.forall (P := fun (z : X × Point n) (v : Point n × ℝ) =>
    v ∈ Metric.ball c ρ → Tr v K (fun x => f (z.1, x)) z.2) ?_
  have h3 : DefP S fun q : (X × Point n) × (Point n × ℝ) => q.2 ∈ Metric.ball c ρ := by
    have h4 : DefP S fun q : (X × Point n) × (Point n × ℝ) => max ‖q.2.1 - c.1‖ |q.2.2 - c.2| < ρ :=
      DefP.lt (by fun_prop) (by fun_prop)
    exact h4.congr fun q => by rw [Metric.mem_ball, dist_eq_norm]; rfl
  exact h3.imp (h2.comp (f := fun q : (X × Point n) × (Point n × ℝ) => ((q.1.1, q.2), q.1.2)) (by fun_prop))

end tools

/-- The frontiers of the members of the family are covered by finitely many definable families
that are transversal to `v`, with one constant. -/
def Directed (S : OMinimal) {X V : Type*} [Coord X] [Coord V] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : X × V → Prop) (v : V) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (F : ι → X × V → Prop) (K : ℝ), 0 ≤ K ∧ (∀ i, DefP S (F i)) ∧
    (∀ e, frontier {x | U (e, x)} ⊆ ⋃ i, {x | F i (e, x)}) ∧ ∀ i e, LV v K {x | F i (e, x)}

/-- The statement of the decomposition for the space `V`. -/
def DirCover (S : OMinimal) (V : Type) [Coord V] [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∀ (X : Type) [Coord X] (U : X × V → Prop), DefP S U → (∀ e, IsOpen {x | U (e, x)}) →
    ∀ Ω : Set V, IsOpen Ω → Ω.Nonempty →
      ∃ (ι : Type) (_ : Finite ι) (W : ι → X × V → Prop) (v : ι → V),
        (∀ i, DefP S (W i) ∧ (∀ e, IsOpen {x | W i (e, x)}) ∧ v i ∈ Ω ∧ Directed S (W i) (v i) ∧
          ∀ z, W i z → U z) ∧
        ∀ e, interior {x | U (e, x) ∧ ¬ ∃ i, W i (e, x)} = ∅

/-- The frontier of a band over an open set. -/
theorem frontier_band {V : Type*} [NormedAddCommGroup V] {B : Set V} (hB : IsOpen B) {a b : Prop} {f g : V → ℝ}
    (hf : a → ∀ x ∈ B, ContinuousAt f x) (hg : b → ∀ x ∈ B, ContinuousAt g x) :
    IsOpen {z : V × ℝ | z.1 ∈ B ∧ (a → f z.1 < z.2) ∧ (b → z.2 < g z.1)} ∧
    frontier {z : V × ℝ | z.1 ∈ B ∧ (a → f z.1 < z.2) ∧ (b → z.2 < g z.1)} ⊆
      {z | z.1 ∈ frontier B} ∪ ({z | a ∧ z.1 ∈ B ∧ z.2 = f z.1} ∪ {z | b ∧ z.1 ∈ B ∧ z.2 = g z.1}) := by
  have hopen : IsOpen {z : V × ℝ | z.1 ∈ B ∧ (a → f z.1 < z.2) ∧ (b → z.2 < g z.1)} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, t⟩ ⟨hx, h1, h2⟩
    have e1 : ∀ᶠ z : V × ℝ in 𝓝 (x, t), z.1 ∈ B := continuous_fst.tendsto (x, t) (hB.mem_nhds hx)
    have e2 : ∀ᶠ z : V × ℝ in 𝓝 (x, t), a → f z.1 < z.2 := by
      by_cases ha : a
      · have h3 : ContinuousAt (fun z : V × ℝ => f z.1) (x, t) :=
          ContinuousAt.comp (f := Prod.fst) (hf ha x hx) continuousAt_fst
        filter_upwards [h3.eventually_lt continuousAt_snd (h1 ha)] with z hz _ using hz
      · exact Eventually.of_forall fun _ h => absurd h ha
    have e3 : ∀ᶠ z : V × ℝ in 𝓝 (x, t), b → z.2 < g z.1 := by
      by_cases hb : b
      · have h3 : ContinuousAt (fun z : V × ℝ => g z.1) (x, t) :=
          ContinuousAt.comp (f := Prod.fst) (hg hb x hx) continuousAt_fst
        filter_upwards [continuousAt_snd.eventually_lt h3 (h2 hb)] with z hz _ using hz
      · exact Eventually.of_forall fun _ h => absurd h hb
    filter_upwards [e1, e2, e3] with z h4 h5 h6 using ⟨h4, h5, h6⟩
  refine ⟨hopen, ?_⟩
  rintro ⟨x, t⟩ hz
  rw [hopen.frontier_eq] at hz
  obtain ⟨hcl, hnot⟩ := hz
  have hxcl : x ∈ closure B := by
    refine closure_mono ?_ (image_closure_subset_closure_image continuous_fst (mem_image_of_mem Prod.fst hcl))
    rintro _ ⟨z, hz, rfl⟩; exact hz.1
  by_cases hx : x ∈ B
  swap
  · exact Or.inl (show x ∈ frontier B by rw [hB.frontier_eq]; exact ⟨hxcl, hx⟩)
  right
  -- limits of the strict inequalities
  have h1 : a → f x ≤ t := fun ha => by
    have h3 : ContinuousAt (fun z : V × ℝ => z.2 - f z.1) (x, t) :=
      continuousAt_snd.sub (ContinuousAt.comp (f := Prod.fst) (hf ha x hx) continuousAt_fst)
    by_contra h4
    push Not at h4
    have h5 : ∀ᶠ z : V × ℝ in 𝓝 (x, t), z.2 - f z.1 < 0 :=
      h3.eventually_lt continuousAt_const (show t - f x < 0 by linarith)
    obtain ⟨z, hz1, hz2⟩ := (mem_closure_iff_frequently.1 hcl).and_eventually h5 |>.exists
    have := hz1.2.1 ha
    linarith
  have h2 : b → t ≤ g x := fun hb => by
    have h3 : ContinuousAt (fun z : V × ℝ => g z.1 - z.2) (x, t) :=
      (ContinuousAt.comp (f := Prod.fst) (hg hb x hx) continuousAt_fst).sub continuousAt_snd
    by_contra h4
    push Not at h4
    have h5 : ∀ᶠ z : V × ℝ in 𝓝 (x, t), g z.1 - z.2 < 0 :=
      h3.eventually_lt continuousAt_const (show g x - t < 0 by linarith)
    obtain ⟨z, hz1, hz2⟩ := (mem_closure_iff_frequently.1 hcl).and_eventually h5 |>.exists
    have := hz1.2.2 hb
    linarith
  by_cases h3 : a ∧ t = f x
  · exact Or.inl ⟨h3.1, hx, h3.2⟩
  by_cases h4 : b ∧ t = g x
  · exact Or.inr ⟨h4.1, hx, h4.2⟩
  exact absurd ⟨hx, fun ha => lt_of_le_of_ne (h1 ha) fun h => h3 ⟨ha, h.symm⟩,
    fun hb => lt_of_le_of_ne (h2 hb) fun h => h4 ⟨hb, h⟩⟩ hnot

end LinearFlow
