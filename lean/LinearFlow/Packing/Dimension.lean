module

public import LinearFlow.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.OuterMeasure.OfFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Packing dimension

Mathlib has no packing dimension. We use the standard definition (Tricot; Falconer,
*Fractal Geometry*, Section 3.4): the packing premeasure is the supremum of `∑ (2 r_i)^s`
over finite families of disjoint closed balls with centers in the set and radii at most `δ`,
its limit for `δ → 0` generates an outer measure, and the packing dimension is its critical
exponent. We prove countable stability and the bound by covering numbers.
-/

@[expose] public section


open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section
namespace LinearFlow

variable {X : Type*} [MetricSpace X]

theorem packPre_empty (s δ : ℝ) : packPre s δ (∅ : Set X) = 0 := by
  refine le_antisymm (iSup₂_le fun B hB => ?_) zero_le
  have : B = ∅ := Finset.eq_empty_of_forall_notMem fun b hb => hB.center b hb
  simp [this]

theorem packPre0_anti {s s' : ℝ} (h : s ≤ s') (E : Set X) :
    packPre0 s' E ≤ packPre0 s E := by
  refine le_iInf₂ fun δ hδ => ?_
  refine iInf₂_le_of_le (min δ (1 / 2)) (by positivity) (iSup₂_le fun B hB => ?_)
  have hB' : IsPacking E δ B := ⟨hB.center, hB.pos, fun b hb => (hB.le b hb).trans (min_le_left _ _),
    hB.disjoint⟩
  refine le_trans (Finset.sum_le_sum fun b hb => ?_) (le_iSup₂ (f := fun (B : Finset (X × ℝ))
    (_ : IsPacking E δ B) => ∑ b ∈ B, ENNReal.ofReal ((2 * b.2) ^ s)) B hB')
  apply ENNReal.ofReal_le_ofReal
  have h1 := hB.pos b hb
  have h2 : b.2 ≤ 1 / 2 := (hB.le b hb).trans (min_le_right _ _)
  exact Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) h

theorem packMeas_anti {s s' : ℝ} (h : s ≤ s') (E : Set X) :
    packMeas s' E ≤ packMeas s E := by
  simp only [packMeas, OuterMeasure.ofFunction_apply]
  exact iInf_mono fun t => iInf_mono fun _ => tsum_le_tsum fun i => packPre0_anti h _

theorem packMeas_eq_zero_of_dimP_lt {E : Set X} {s : ℝ≥0} (h : dimP E < s) :
    packMeas (s : ℝ) E = 0 := by
  obtain ⟨s', hs', hlt⟩ : ∃ s' : ℝ≥0, packMeas (s' : ℝ) E = 0 ∧ (s' : ℝ≥0∞) < s := by
    simpa [dimP, iInf_lt_iff] using h
  refine le_antisymm ?_ zero_le
  rw [← hs']
  exact packMeas_anti (by exact_mod_cast hlt.le) E

theorem dimP_le_of_forall {E : Set X} {d : ℝ≥0∞} (h : ∀ s : ℝ≥0, d < s → packMeas (s : ℝ) E = 0) :
    dimP E ≤ d := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨s, hs1, hs2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  exact (iInf₂_le s (h s hs1)).trans_lt hs2

theorem dimP_mono {E E' : Set X} (h : E ⊆ E') : dimP E ≤ dimP E' :=
  dimP_le_of_forall fun s hs => le_antisymm
    (((packMeas (s : ℝ)).mono h).trans (packMeas_eq_zero_of_dimP_lt hs).le) zero_le

/-- Packing dimension is countably stable. -/
theorem dimP_iUnion_le {ι : Type*} [Countable ι] {E : ι → Set X} {d : ℝ≥0∞}
    (h : ∀ i, dimP (E i) ≤ d) : dimP (⋃ i, E i) ≤ d :=
  dimP_le_of_forall fun _ hs =>
    measure_iUnion_null fun i => packMeas_eq_zero_of_dimP_lt ((h i).trans_lt hs)

theorem dimP_empty : dimP (∅ : Set X) = 0 :=
  le_antisymm (iInf₂_le_of_le 0 (by simp) (by simp)) zero_le

/-- `E` has, for every `T ∈ ℕ`, a cover by at most `C e^{bT}` sets of diameter at most `C e^{-aT}`.
This is how Section 6 bounds the upper box dimension by `b/a`. -/
def HasCovers (E : Set X) (a b C : ℝ) : Prop :=
  ∀ T : ℕ, ∃ 𝒜 : Finset (Set X), (𝒜.card : ℝ) ≤ C * Real.exp (b * T) ∧ E ⊆ ⋃₀ (𝒜 : Set (Set X)) ∧
    ∀ A ∈ 𝒜, ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ C * Real.exp (-a * T)

section covers
variable {E : Set X} {a b C : ℝ}

/-- One packing at small scale: the balls are grouped by size, and each group is counted by a cover. -/
theorem packing_sum_le (ha : 0 < a) (hC : 0 < C) (h : HasCovers E a b C) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : b < a * s) (N : ℕ) {B : Finset (X × ℝ)} (hB : IsPacking E (C * Real.exp (-a * N)) B) :
    ∑ b' ∈ B, (2 * b'.2) ^ s ≤ C * Real.exp b * (2 * C) ^ s *
      (Real.exp (b - a * s) ^ N * (1 - Real.exp (b - a * s))⁻¹) := by
  classical
  set q := Real.exp (b - a * s) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  -- the scale of a ball
  let u : X × ℝ → ℝ := fun b' => Real.log (C / b'.2) / a
  let k : X × ℝ → ℕ := fun b' => ⌊u b'⌋₊
  have hu : ∀ b' ∈ B, b'.2 = C * Real.exp (-a * u b') := fun b' hb' => by
    have h1 := hB.pos b' hb'
    have h2 : -a * u b' = -Real.log (C / b'.2) := by simp only [u]; field_simp
    rw [h2, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  have huN : ∀ b' ∈ B, (N : ℝ) ≤ u b' := fun b' hb' => by
    have h1 := hB.le b' hb'
    rw [hu b' hb'] at h1
    have h2 := Real.exp_le_exp.1 (le_of_mul_le_mul_left h1 hC)
    nlinarith
  have hkN : ∀ b' ∈ B, N ≤ k b' := fun b' hb' => Nat.le_floor (huN b' hb')
  have hk1 : ∀ b' ∈ B, b'.2 ≤ C * Real.exp (-a * k b') := fun b' hb' => by
    rw [hu b' hb']
    have h1 : (k b' : ℝ) ≤ u b' := Nat.floor_le ((Nat.cast_nonneg N).trans (huN b' hb'))
    gcongr C * ?_
    apply Real.exp_le_exp.2; nlinarith
  have hk2 : ∀ b' ∈ B, C * Real.exp (-a * (k b' + 1 : ℕ)) < b'.2 := fun b' hb' => by
    have h1 : u b' < k b' + 1 := Nat.lt_floor_add_one _
    have h2 := hu b' hb'
    calc C * Real.exp (-a * (k b' + 1 : ℕ)) < C * Real.exp (-a * u b') := by
          gcongr C * ?_
          apply Real.exp_lt_exp.2; push_cast; nlinarith
      _ = b'.2 := h2.symm
  -- count one group
  have hgroup : ∀ j : ℕ, ((B.filter fun b' => k b' = j).card : ℝ) ≤ C * Real.exp (b * (j + 1 : ℕ)) := by
    intro j
    obtain ⟨𝒜, hcard, hcov, hdiam⟩ := h (j + 1)
    refine le_trans ?_ hcard
    have hch : ∀ b' ∈ B.filter (fun b' => k b' = j), ∃ A ∈ 𝒜, b'.1 ∈ A := fun b' hb' => by
      obtain ⟨A, hA, hbA⟩ := hcov (hB.center b' (Finset.mem_filter.1 hb').1)
      exact ⟨A, hA, hbA⟩
    choose! A hA hbA using hch
    have hinj : Set.InjOn A (B.filter fun b' => k b' = j : Finset (X × ℝ)) := by
      intro b₁ h₁ b₂ h₂ he
      by_contra hne
      have h₁' := Finset.mem_filter.1 (Finset.mem_coe.1 h₁)
      have h₂' := Finset.mem_filter.1 (Finset.mem_coe.1 h₂)
      have hd := hB.disjoint (Finset.mem_coe.2 h₁'.1) (Finset.mem_coe.2 h₂'.1) hne
      have h3 : dist b₂.1 b₁.1 ≤ C * Real.exp (-a * (j + 1 : ℕ)) :=
        hdiam _ (hA b₁ (Finset.mem_coe.1 h₁)) _ (by rw [he]; exact hbA b₂ (Finset.mem_coe.1 h₂)) _
          (hbA b₁ (Finset.mem_coe.1 h₁))
      have h4 := hk2 b₁ h₁'.1
      rw [h₁'.2] at h4
      exact Set.disjoint_left.1 hd (Metric.mem_closedBall.2 (h3.trans h4.le))
        (Metric.mem_closedBall_self (hB.pos b₂ h₂'.1).le)
    exact_mod_cast Finset.card_le_card_of_injOn A (fun b' hb' => hA b' hb') hinj
  -- sum over the groups
  have hmaps : ∀ b' ∈ B, k b' ∈ B.image k := fun b' hb' => Finset.mem_image_of_mem _ hb'
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hone : ∀ j ∈ B.image k, ∑ b' ∈ B.filter (fun b' => k b' = j), (2 * b'.2) ^ s ≤
      C * Real.exp b * (2 * C) ^ s * q ^ j := by
    intro j _
    have h1 : ∀ b' ∈ B.filter (fun b' => k b' = j), (2 * b'.2) ^ s ≤ (2 * (C * Real.exp (-a * j))) ^ s := by
      intro b' hb'
      have hb := Finset.mem_filter.1 hb'
      have h2 := hk1 b' hb.1
      rw [hb.2] at h2
      have h3 := hB.pos b' hb.1
      exact Real.rpow_le_rpow (by positivity) (by linarith) hs0
    calc ∑ b' ∈ B.filter (fun b' => k b' = j), (2 * b'.2) ^ s
        ≤ ((B.filter fun b' => k b' = j).card : ℝ) * (2 * (C * Real.exp (-a * j))) ^ s := by
          rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ h1
      _ ≤ C * Real.exp (b * (j + 1 : ℕ)) * (2 * (C * Real.exp (-a * j))) ^ s := by
          gcongr; exact hgroup j
      _ = C * Real.exp b * (2 * C) ^ s * q ^ j := by
          have e1 : (2 * (C * Real.exp (-a * j))) ^ s = (2 * C) ^ s * Real.exp (-a * j * s) := by
            rw [← mul_assoc, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
          have e2 : q ^ j = Real.exp (b * j) * Real.exp (-a * j * s) := by
            rw [hq, ← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
          have e3 : Real.exp (b * (j + 1 : ℕ)) = Real.exp b * Real.exp (b * j) := by
            rw [← Real.exp_add]; push_cast; ring_nf
          rw [e1, e2, e3]; ring
  refine (Finset.sum_le_sum hone).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- geometric series
  have hsub : ∀ j ∈ B.image k, N ≤ j := fun j hj => by
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hj; exact hkN b' hb'
  have himage : ∑ i ∈ (B.image k).image (fun j => j - N), q ^ i = ∑ j ∈ B.image k, q ^ (j - N) := by
    refine Finset.sum_image fun i hi j hj he => ?_
    have h1 := hsub i hi
    have h2 := hsub j hj
    have he' : i - N = j - N := he
    omega
  calc ∑ j ∈ B.image k, q ^ j = ∑ j ∈ B.image k, q ^ N * q ^ (j - N) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← pow_add, Nat.add_sub_cancel' (hsub j hj)]
    _ = q ^ N * ∑ j ∈ B.image k, q ^ (j - N) := by rw [Finset.mul_sum]
    _ = q ^ N * ∑ i ∈ (B.image k).image (fun j => j - N), q ^ i := by rw [himage]
    _ ≤ q ^ N * (1 - q)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← tsum_geometric_of_lt_one hq0.le hq1]
        exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ fun i _ => by positivity

/-- Packing dimension is at most the exponent of the covers. -/
theorem dimP_le_of_covers (ha : 0 < a) (hC : 0 < C) (h : HasCovers E a b C) :
    dimP E ≤ ENNReal.ofReal (b / a) := by
  refine dimP_le_of_forall fun s hs => ?_
  have hs' : b < a * s := by
    have h1 : b / a < s := by
      rcases le_or_gt (b / a) 0 with h0 | h0
      · rcases eq_or_lt_of_le s.2 with h2 | h2
        · exfalso
          have : s = 0 := NNReal.eq h2.symm
          rw [this] at hs; simp at hs
        · exact h0.trans_lt h2
      · rw [ENNReal.ofReal_lt_coe_iff h0.le] at hs
        exact hs
    rw [div_lt_iff₀ ha] at h1; linarith
  have hq1 : Real.exp (b - a * s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  refine le_antisymm (le_trans (OuterMeasure.ofFunction_le E) ?_) zero_le
  -- the premeasure vanishes
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (C * Real.exp b * (2 * C) ^ (s:ℝ) *
      (Real.exp (b - a * s) ^ N * (1 - Real.exp (b - a * s))⁻¹))) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (b - a * s)).le hq1
    have h2 := ((h1.mul_const (1 - Real.exp (b - a * s))⁻¹).const_mul (C * Real.exp b * (2 * C) ^ (s:ℝ)))
    rw [zero_mul, mul_zero] at h2
    simpa using ENNReal.tendsto_ofReal h2
  refine ge_of_tendsto' hlim fun N => ?_
  refine iInf₂_le_of_le (C * Real.exp (-a * N)) (by positivity) (iSup₂_le fun B hB => ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun b' hb' => by have := hB.pos b' hb'; positivity]
  exact ENNReal.ofReal_le_ofReal (packing_sum_le ha hC h s.2 hs' N hB)

/-- The same bound for the Hausdorff dimension. -/
theorem dimH_le_of_covers (ha : 0 < a) (hC : 0 < C) (h : HasCovers E a b C) :
    dimH E ≤ ENNReal.ofReal (b / a) := by
  borelize X
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨s, hs1, hs2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  refine lt_of_le_of_lt ?_ hs2
  have hspos : (0:ℝ) < s := by
    have : (0:ℝ≥0∞) < s := lt_of_le_of_lt zero_le hs1
    exact_mod_cast this
  have hs' : b < a * s := by
    have h1 : b / a < s := by
      rcases le_or_gt (b / a) 0 with h0 | h0
      · exact h0.trans_lt hspos
      · rwa [ENNReal.ofReal_lt_coe_iff h0.le] at hs1
    rw [div_lt_iff₀ ha] at h1; linarith
  have hq1 : Real.exp (b - a * s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  apply dimH_le_of_hausdorffMeasure_ne_top
  choose 𝒜 hcard hcov hdiam using h
  have hr : Tendsto (fun T : ℕ => ENNReal.ofReal (C * Real.exp (-a * T))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℕ => C * Real.exp (-a * T)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun T : ℕ => -a * (T : ℝ)) atTop atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C
    simpa using ENNReal.tendsto_ofReal h1
  have hdiam' : ∀ T, ∀ A : 𝒜 T, Metric.ediam (A : Set X) ≤ ENNReal.ofReal (C * Real.exp (-a * T)) :=
    fun T A => Metric.ediam_le fun x hx y hy => by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hdiam T A A.2 x hx y hy)
  have hle := Measure.hausdorffMeasure_le_liminf_sum (s : ℝ) E _ hr (fun T (A : 𝒜 T) => (A : Set X))
    (Eventually.of_forall hdiam') (Eventually.of_forall fun T x hx => by
      obtain ⟨A, hA, hxA⟩ := hcov T hx
      exact mem_iUnion.2 ⟨⟨A, hA⟩, hxA⟩)
  refine ne_of_lt (lt_of_le_of_lt hle ?_)
  have hbound : ∀ T : ℕ, ∑ A : 𝒜 T, Metric.ediam (A : Set X) ^ (s:ℝ) ≤
      ENNReal.ofReal (C * C ^ (s:ℝ) * Real.exp (b - a * s) ^ T) := by
    intro T
    calc ∑ A : 𝒜 T, Metric.ediam (A : Set X) ^ (s:ℝ)
        ≤ ∑ _A : 𝒜 T, ENNReal.ofReal (C * Real.exp (-a * T)) ^ (s:ℝ) :=
          Finset.sum_le_sum fun A _ => ENNReal.rpow_le_rpow (hdiam' T A) s.2
      _ = ENNReal.ofReal ((𝒜 T).card * (C * Real.exp (-a * T)) ^ (s:ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            ENNReal.ofReal_rpow_of_nonneg (x := C * Real.exp (-a * T)) (by positivity) (NNReal.coe_nonneg s), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have e1 : (C * Real.exp (-a * T)) ^ (s:ℝ) = C ^ (s:ℝ) * Real.exp (-a * T * s) := by
            rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul]
          have e2 : Real.exp (b - a * s) ^ T = Real.exp (b * T) * Real.exp (-a * T * s) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
          rw [e1, e2]
          calc ((𝒜 T).card : ℝ) * (C ^ (s:ℝ) * Real.exp (-a * T * s))
              ≤ C * Real.exp (b * T) * (C ^ (s:ℝ) * Real.exp (-a * T * s)) := by
                gcongr; exact hcard T
            _ = _ := by ring
  have hlim : Tendsto (fun T : ℕ => ENNReal.ofReal (C * C ^ (s:ℝ) * Real.exp (b - a * s) ^ T)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (b - a * s)).le hq1).const_mul
      (C * C ^ (s:ℝ))
    rw [mul_zero] at h1
    simpa using ENNReal.tendsto_ofReal h1
  calc liminf (fun T : ℕ => ∑ A : 𝒜 T, Metric.ediam (A : Set X) ^ (s:ℝ)) atTop
      ≤ liminf (fun T : ℕ => ENNReal.ofReal (C * C ^ (s:ℝ) * Real.exp (b - a * s) ^ T)) atTop :=
        liminf_le_liminf (Eventually.of_forall hbound)
    _ = 0 := hlim.liminf_eq
    _ < ⊤ := ENNReal.zero_lt_top

/-- Covers are transported by Lipschitz maps. -/
theorem HasCovers.image {Y : Type*} [MetricSpace Y] (h : HasCovers E a b C) {f : X → Y}
    {K : ℝ} (hK : 0 ≤ K) (hf : ∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) ≤ K * dist x y) :
    HasCovers (f '' E) a b (max C (K * C)) := by
  classical
  intro T
  obtain ⟨𝒜, hcard, hcov, hdiam⟩ := h T
  refine ⟨𝒜.image fun A => f '' (A ∩ E), ?_, ?_, ?_⟩
  · calc (((𝒜.image fun A => f '' (A ∩ E)).card : ℕ) : ℝ) ≤ 𝒜.card := by
          exact_mod_cast Finset.card_image_le
      _ ≤ C * Real.exp (b * T) := hcard
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨A, hA, hxA⟩ := hcov hx
    exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hA), x, ⟨hxA, hx⟩, rfl⟩
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hA'
    rintro _ ⟨x, ⟨hxA, hxE⟩, rfl⟩ _ ⟨y, ⟨hyA, hyE⟩, rfl⟩
    calc dist (f x) (f y) ≤ K * dist x y := hf x hxE y hyE
      _ ≤ K * (C * Real.exp (-a * T)) := by gcongr; exact hdiam A hA x hxA y hyA
      _ = K * C * Real.exp (-a * T) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end covers

end LinearFlow
