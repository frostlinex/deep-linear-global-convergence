module

public import LinearFlow.Packing.Dimension
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Control: Hausdorff dimension is at most packing dimension

This standard inequality is a test of the definition of `dimP`. It would fail if `dimP` were too
small.
-/

@[expose] public section


open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section
namespace LinearFlow

variable {X : Type*} [MetricSpace X]

theorem packPre_mono_delta {s δ δ' : ℝ} (h : δ ≤ δ') (E : Set X) : packPre s δ E ≤ packPre s δ' E :=
  iSup₂_le fun B hB => le_iSup₂ (f := fun (B : Finset (X × ℝ)) (_ : IsPacking E δ' B) =>
    ∑ b ∈ B, ENNReal.ofReal ((2 * b.2) ^ s)) B ⟨hB.center, hB.pos, fun b hb => (hB.le b hb).trans h, hB.disjoint⟩

/-- `Hˢ(E) ≤ 5ˢ Pˢ_0(E)`. -/
theorem hausdorff_le_packPre0 [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 ≤ s) (E : Set X) :
    μH[s] E ≤ ENNReal.ofReal (5 ^ s) * packPre0 s E := by
  classical
  -- it suffices to compare with `P^s_δ` for one `δ`
  have hc : ENNReal.ofReal (5 ^ s) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have key : ∀ δ : ℝ, 0 < δ → μH[s] E ≤ ENNReal.ofReal (5 ^ s) * packPre s δ E := by
    intro δ hδ
    by_cases htop : packPre s δ E = ⊤
    · rw [htop, ENNReal.mul_top hc]; exact le_top
    -- maximal families of disjoint balls of radius `δ/(n+1)`
    let r : ℕ → ℝ := fun n => δ / (n + 1)
    have hr : ∀ n, 0 < r n := fun n => by positivity
    have hrδ : ∀ n, r n ≤ δ := fun n => div_le_self hδ.le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    have hex : ∀ n, ∃ u ⊆ E, u.PairwiseDisjoint (fun a => Metric.closedBall a (r n)) ∧
        ∀ a ∈ E, ∃ b ∈ u, Metric.closedBall a (r n) ⊆ Metric.closedBall b (5 * r n) := fun n =>
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall E id (fun _ => r n) (r n)
        (fun _ _ => le_rfl) 5 (by norm_num)
    choose u huE hud huc using hex
    -- every finite subfamily is a packing
    have hsum : ∀ n (F : Finset X), (F : Set X) ⊆ u n →
        (F.card : ℝ≥0∞) * ENNReal.ofReal ((2 * r n) ^ s) ≤ packPre s δ E := by
      intro n F hF
      have hinj : Function.Injective fun a : X => (a, r n) := fun a b h => (Prod.mk.inj h).1
      have hB : IsPacking E δ (F.image fun a => (a, r n)) := by
        refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, ?_⟩
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb; exact huE n (hF ha)
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb; exact hr n
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb; exact hrδ n
        · intro b hb b' hb' hne
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
          obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb')
          exact hud n (hF ha) (hF ha') fun h => hne (by rw [h])
      refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (B : Finset (X × ℝ)) (_ : IsPacking E δ B) =>
        ∑ b ∈ B, ENNReal.ofReal ((2 * b.2) ^ s)) _ hB)
      rw [Finset.sum_image fun a _ b _ h => hinj h]
      show _ = ∑ _x ∈ F, ENNReal.ofReal ((2 * r n) ^ s)
      rw [Finset.sum_const, nsmul_eq_mul]
    -- hence the families are finite
    have hfin : ∀ n, (u n).Finite := by
      intro n
      by_contra hinf
      have hpos : 0 < ENNReal.ofReal ((2 * r n) ^ s) := ENNReal.ofReal_pos.2 (by have := hr n; positivity)
      obtain ⟨M, hM⟩ := ENNReal.exists_nat_mul_gt hpos.ne' htop
      obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf M
      have := hsum n F hF
      rw [hcard] at this
      exact absurd hM (not_lt.2 this)
    have hcount : ∀ n, Countable (u n) := fun n => (hfin n).countable.to_subtype
    have hdiam : ∀ n (a : u n), Metric.ediam (Metric.closedBall (a : X) (5 * r n)) ≤ ENNReal.ofReal (10 * r n) := by
      intro n a
      refine Metric.ediam_le_of_forall_dist_le fun x hx y hy => ?_
      calc dist x y ≤ dist x a + dist y a := dist_triangle_right _ _ _
        _ ≤ 5 * r n + 5 * r n := add_le_add hx hy
        _ = _ := by ring
    have hr0 : Tendsto (fun n => ENNReal.ofReal (10 * r n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 10 * r n) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (10 * δ)
        rw [mul_zero] at this
        refine this.congr fun n => ?_
        simp only [r]; ring
      simpa using ENNReal.tendsto_ofReal h1
    have h1 := Measure.hausdorffMeasure_le_liminf_tsum s E (fun n => ENNReal.ofReal (10 * r n)) hr0
      (fun n (a : u n) => Metric.closedBall (a : X) (5 * r n)) (Eventually.of_forall hdiam)
      (Eventually.of_forall fun n x hx => by
        obtain ⟨b, hb, hsub⟩ := huc n x hx
        exact mem_iUnion.2 ⟨⟨b, hb⟩, hsub (Metric.mem_closedBall_self (hr n).le)⟩)
    refine h1.trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    have := (hfin n).fintype
    rw [tsum_fintype]
    calc ∑ a : u n, Metric.ediam (Metric.closedBall (a : X) (5 * r n)) ^ s
        ≤ ∑ _a : u n, ENNReal.ofReal (5 ^ s) * ENNReal.ofReal ((2 * r n) ^ s) := by
          refine Finset.sum_le_sum fun a _ => ?_
          refine (ENNReal.rpow_le_rpow (hdiam n a) hs).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_rpow_of_nonneg (by have := hr n; positivity) hs, ← ENNReal.ofReal_mul (by positivity),
            ← Real.mul_rpow (by norm_num) (by have := hr n; positivity)]
          congr 2; ring
      _ = ENNReal.ofReal (5 ^ s) * (((hfin n).toFinset.card : ℝ≥0∞) * ENNReal.ofReal ((2 * r n) ^ s)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Set.toFinset_card, Finite.toFinset_eq_toFinset]
          ring
      _ ≤ _ := mul_le_mul_right (hsum n _ (by rw [Finite.coe_toFinset])) _
  rw [packPre0, ENNReal.mul_iInf_of_ne hc ENNReal.ofReal_ne_top]
  refine le_iInf fun δ => ?_
  by_cases hδ : 0 < δ
  · rw [iInf_pos hδ]; exact key δ hδ
  · rw [iInf_neg hδ, ENNReal.mul_top hc]; exact le_top

/-- **Hausdorff dimension is at most packing dimension.** -/
theorem dimH_le_dimP (E : Set X) : dimH E ≤ dimP E := by
  borelize X
  refine le_iInf₂ fun s hs => ?_
  have h1 : (μH[(s : ℝ)] : Measure X).toOuterMeasure ≤ ENNReal.ofReal (5 ^ (s : ℝ)) • packMeas (s : ℝ) := by
    rw [packMeas, OuterMeasure.smul_ofFunction ENNReal.ofReal_ne_top, OuterMeasure.le_ofFunction]
    intro A
    exact hausdorff_le_packPre0 s.2 A
  have h2 : μH[(s : ℝ)] E = 0 := by
    have h3 := h1 E
    rw [_root_.smul_apply, hs, smul_zero] at h3
    exact le_antisymm h3 zero_le
  exact dimH_le_of_hausdorffMeasure_ne_top (by rw [h2]; exact ENNReal.zero_ne_top)


end LinearFlow
