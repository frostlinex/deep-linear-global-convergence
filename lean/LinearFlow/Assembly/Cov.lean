module

public import LinearFlow.Packing.ClassCount
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Countable unions of classes and transport to the initial points
-/

@[expose] public section


open Set Filter Topology
open DefinableGradient
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section
namespace LinearFlow

variable {n ℓ : ℕ}

/-- The initial points of the curves with property `P` have packing and Hausdorff dimension
at most `d`. -/
def Cov (P : (ℝ → Point n) → Prop) (d : ℝ≥0∞) : Prop :=
  dimP {y | ∃ x, P x ∧ x 0 = y} ≤ d ∧ dimH {y | ∃ x, P x ∧ x 0 = y} ≤ d

theorem Cov.mono {P P' : (ℝ → Point n) → Prop} {d : ℝ≥0∞} (h : Cov P' d) (hP : ∀ x, P x → P' x) :
    Cov P d := by
  have hs : {y | ∃ x, P x ∧ x 0 = y} ⊆ {y | ∃ x, P' x ∧ x 0 = y} := fun y ⟨x, hx, hy⟩ => ⟨x, hP x hx, hy⟩
  exact ⟨(dimP_mono hs).trans h.1, (dimH_mono hs).trans h.2⟩

theorem Cov.le {P : (ℝ → Point n) → Prop} {d d' : ℝ≥0∞} (h : Cov P d) (hd : d ≤ d') : Cov P d' :=
  ⟨h.1.trans hd, h.2.trans hd⟩

/-- Countable stability: one may fix one item from a countable set at a time. -/
theorem Cov.exists {ι : Type*} [Countable ι] {P : ι → (ℝ → Point n) → Prop} {d : ℝ≥0∞}
    (h : ∀ i, Cov (P i) d) : Cov (fun x => ∃ i, P i x) d := by
  have hs : {y | ∃ x, (∃ i, P i x) ∧ x 0 = y} = ⋃ i, {y | ∃ x, P i x ∧ x 0 = y} := by
    ext y; simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨x, ⟨i, hi⟩, hy⟩; exact ⟨i, x, hi, hy⟩
    · rintro ⟨i, x, hi, hy⟩; exact ⟨x, ⟨i, hi⟩, hy⟩
  constructor
  · rw [hs]; exact dimP_iUnion_le fun i => (h i).1
  · rw [hs, dimH_iUnion]; exact iSup_le fun i => (h i).2

theorem Cov.of_false {P : (ℝ → Point n) → Prop} {d : ℝ≥0∞} (h : ∀ x, ¬ P x) : Cov P d := by
  have hs : {y | ∃ x, P x ∧ x 0 = y} = ∅ := by
    ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨x, hx, -⟩; exact h x hx
  constructor
  · rw [hs, dimP_empty]; exact zero_le
  · rw [hs, dimH_empty]; exact zero_le

/-- An open subset of `ℝⁿ` has a sequence of compact subsets such that every compact subset
is contained in one of them. -/
theorem exists_compact_exhaustion {O : Set (Point n)} (hO : IsOpen O) :
    ∃ K : ℕ → Set (Point n), (∀ j, IsCompact (K j) ∧ K j ⊆ O) ∧
      ∀ C, IsCompact C → C ⊆ O → ∃ j, C ⊆ K j := by
  have : LocallyCompactSpace O := hO.locallyCompactSpace
  let E : CompactExhaustion O := CompactExhaustion.choice O
  refine ⟨fun j => Subtype.val '' (E j), fun j => ⟨(E.isCompact j).image continuous_subtypeVal, ?_⟩,
    fun C hC hCO => ?_⟩
  · rintro _ ⟨y, -, rfl⟩; exact y.2
  · have h1 : IsCompact (Subtype.val ⁻¹' C : Set O) := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_self_of_subset_right hCO]
      exact hC
    obtain ⟨j, hj⟩ := E.exists_superset_of_isCompact h1
    exact ⟨j, fun y hy => ⟨⟨y, hCO hy⟩, hj hy, rfl⟩⟩

theorem HasCovers.mono {X : Type*} [MetricSpace X] {E E' : Set X} {a b C : ℝ} (h : HasCovers E' a b C)
    (hs : E ⊆ E') : HasCovers E a b C := fun T => by
  obtain ⟨𝒜, h1, h2, h3⟩ := h T
  exact ⟨𝒜, h1, hs.trans h2, h3⟩

/-- **Section 6 for one class, at the initial points.** The members of a class that stay in a
fixed compact subset of `O` up to the entry time have initial points of dimension at most the
right side of (6.1). -/
theorem cov_of_class {F : Point n → ℝ} {O K : Set (Point n)} {c : ClassData n ℓ} (V : c.Valid F O)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    Cov (fun x => c.Mem F O x ∧ ∀ t ∈ Icc 0 (Real.exp c.s₀ - 1), x t ∈ K)
      (ENNReal.ofReal ((c.ρ + (c.β - c.γ) * Fintype.card {a : Fin n // c.D.A a < 0} +
        c.β * Module.finrank ℝ c.strip) / (c.β - c.γ))) := by
  classical
  obtain ⟨C, hC, hcov⟩ := ClassData.hasCovers V
  obtain ⟨L, hL⟩ := exists_lipschitz_gradient V.analytic hK hKO
  have hs₀ : 0 < c.s₀ := by linarith [V.s₀_ge]
  have ht₀ : 0 ≤ Real.exp c.s₀ - 1 := by linarith [Real.add_one_le_exp c.s₀]
  have hβγ : 0 < c.β - c.γ := by linarith [V.γ_lt]
  let P : (ℝ → Point n) → Prop := fun x => c.Mem F O x ∧ ∀ t ∈ Icc 0 (Real.exp c.s₀ - 1), x t ∈ K
  let E : Set (Point n) := {y | ∃ x, P x ∧ logTime x c.s₀ = y}
  have hE : HasCovers E (c.β - c.γ) (c.ρ + (c.β - c.γ) * Fintype.card {a : Fin n // c.D.A a < 0} +
      c.β * Module.finrank ℝ c.strip) C :=
    hcov.mono fun y ⟨x, hx, hy⟩ => ⟨x, hx.1, hy⟩
  -- backward estimate from the entry time to the initial time
  have hback : ∀ x x', P x → P x' → dist (x 0) (x' 0) ≤
      Real.exp (L * (Real.exp c.s₀ - 1)) * dist (logTime x c.s₀) (logTime x' c.s₀) := by
    intro x x' hx hx'
    have h1 := backward_dist hL hx.1.flow hx'.1.flow le_rfl ht₀ hx.2 hx'.2
    rw [sub_zero, mul_comm] at h1
    exact h1
  -- the inverse flow map on `E`
  have hch : ∀ y, ∃ z, y ∈ E → ∃ x, P x ∧ logTime x c.s₀ = y ∧ x 0 = z := by
    intro y
    by_cases hy : y ∈ E
    · obtain ⟨x, hx, hxy⟩ := hy; exact ⟨x 0, fun _ => ⟨x, hx, hxy, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose f hf using hch
  have himg := hE.image (f := f) (K := Real.exp (L * (Real.exp c.s₀ - 1))) (Real.exp_pos _).le (by
    intro y hy y' hy'
    obtain ⟨x, hx, rfl, h0⟩ := hf y hy
    obtain ⟨x', hx', rfl, h0'⟩ := hf y' hy'
    rw [← h0, ← h0']
    exact hback x x' hx hx')
  have hsub : {y | ∃ x, P x ∧ x 0 = y} ⊆ f '' E := by
    rintro y ⟨x, hx, rfl⟩
    have hyE : logTime x c.s₀ ∈ E := ⟨x, hx, rfl⟩
    refine ⟨_, hyE, ?_⟩
    obtain ⟨x', hx', he, h0⟩ := hf _ hyE
    have h1 := hback x' x hx' hx
    rw [he, dist_self, mul_zero] at h1
    rw [← h0]; exact dist_le_zero.1 h1
  have hC' : 0 < max C (Real.exp (L * (Real.exp c.s₀ - 1)) * C) := lt_max_of_lt_left hC
  exact ⟨(dimP_mono hsub).trans (dimP_le_of_covers hβγ hC' himg),
    (dimH_mono hsub).trans (dimH_le_of_covers hβγ hC' himg)⟩

end LinearFlow
