module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Controlled paths: the metric part of Lemma 3.1

A path `π` from `x₀` to `x₁` is `δ`-controlled if `π(τ) - τ (x₁ - x₀)` is Lipschitz on `[0,1]` with
the constant `δ |x₁ - x₀|`. For almost every `τ` this gives `|π'(τ) - (x₁ - x₀)| ≤ δ |x₁ - x₀|`. Controlled
paths are lifted from the base to graphs and to bands between two graphs.
-/

@[expose] public section


open Set Filter Topology MeasureTheory
open scoped NNReal

noncomputable section
namespace LinearFlow

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `π` is a `δ`-controlled path in `E` from `x₀` to `x₁`. -/
structure CtrlPath (δ : ℝ) (E : Set V) (x₀ x₁ : V) (π : ℝ → V) : Prop where
  zero : π 0 = x₀
  one : π 1 = x₁
  mem : ∀ τ ∈ Icc (0:ℝ) 1, π τ ∈ E
  slope : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    ‖(π s - π t) - (s - t) • (x₁ - x₀)‖ ≤ δ * ‖x₁ - x₀‖ * |s - t|

/-- Any two points of `E` are joined by a `δ`-controlled path in `E`. -/
def PathCtrl (δ : ℝ) (E : Set V) : Prop := ∀ x₀ ∈ E, ∀ x₁ ∈ E, ∃ π, CtrlPath δ E x₀ x₁ π

theorem CtrlPath.mono {δ δ' : ℝ} {E : Set V} {x₀ x₁ : V} {π : ℝ → V} (h : CtrlPath δ E x₀ x₁ π)
    (hδ : δ ≤ δ') : CtrlPath δ' E x₀ x₁ π :=
  ⟨h.zero, h.one, h.mem, fun s hs t ht => (h.slope s hs t ht).trans (by gcongr)⟩

theorem PathCtrl.mono {δ δ' : ℝ} {E : Set V} (h : PathCtrl δ E) (hδ : δ ≤ δ') : PathCtrl δ' E :=
  fun x₀ h₀ x₁ h₁ => let ⟨π, hπ⟩ := h x₀ h₀ x₁ h₁; ⟨π, hπ.mono hδ⟩

theorem ctrl_of_convex {δ : ℝ} (hδ : 0 ≤ δ) {E : Set V} (hE : Convex ℝ E) : PathCtrl δ E := by
  intro x₀ h₀ x₁ h₁
  refine ⟨fun τ => x₀ + τ • (x₁ - x₀), by simp, by simp, fun τ hτ => ?_, fun s _ t _ => ?_⟩
  · exact hE.add_smul_sub_mem h₀ h₁ hτ
  · have : x₀ + s • (x₁ - x₀) - (x₀ + t • (x₁ - x₀)) - (s - t) • (x₁ - x₀) = 0 := by module
    rw [this, norm_zero]; positivity

theorem ctrl_of_subsingleton {δ : ℝ} {E : Set V} (hE : E.Subsingleton) : PathCtrl δ E := by
  intro x₀ h₀ x₁ h₁
  obtain rfl := hE h₀ h₁
  exact ⟨fun _ => x₀, rfl, rfl, fun _ _ => h₀, fun s _ t _ => by simp⟩

/-- The norm of a difference along a controlled path. -/
theorem CtrlPath.dist_le {δ : ℝ} {E : Set V} {x₀ x₁ : V} {π : ℝ → V} (h : CtrlPath δ E x₀ x₁ π) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : ‖π s - π t‖ ≤ (1 + δ) * ‖x₁ - x₀‖ * |s - t| := by
  have h1 := h.slope s hs t ht
  have h2 : ‖(s - t) • (x₁ - x₀)‖ = ‖x₁ - x₀‖ * |s - t| := by rw [norm_smul, Real.norm_eq_abs, mul_comm]
  calc ‖π s - π t‖ = ‖((π s - π t) - (s - t) • (x₁ - x₀)) + (s - t) • (x₁ - x₀)‖ := by congr 1; abel
    _ ≤ δ * ‖x₁ - x₀‖ * |s - t| + ‖x₁ - x₀‖ * |s - t| := (norm_add_le _ _).trans (by rw [h2]; linarith)
    _ = _ := by ring

theorem CtrlPath.continuousOn {δ : ℝ} {E : Set V} {x₀ x₁ : V} {π : ℝ → V} (h : CtrlPath δ E x₀ x₁ π) :
    ContinuousOn π (Icc 0 1) := by
  have : LipschitzOnWith (Real.toNNReal ((1 + δ) * ‖x₁ - x₀‖)) π (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [dist_eq_norm, Real.dist_eq]
    exact (h.dist_le hs ht).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))
  exact this.continuousOn

/-- Linear changes of coordinates. -/
theorem PathCtrl.image {δ a b : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) {E : Set V} (h : PathCtrl δ E) (T : V →ₗ[ℝ] W)
    (hT : ∀ v, ‖T v‖ ≤ a * ‖v‖) (hT' : ∀ v, ‖v‖ ≤ b * ‖T v‖) : PathCtrl (a * b * δ) (T '' E) := by
  rintro _ ⟨x₀, h₀, rfl⟩ _ ⟨x₁, h₁, rfl⟩
  obtain ⟨π, hπ⟩ := h x₀ h₀ x₁ h₁
  refine ⟨fun τ => T (π τ), by rw [hπ.zero], by rw [hπ.one], fun τ hτ => mem_image_of_mem _ (hπ.mem τ hτ),
    fun s hs t ht => ?_⟩
  have h1 : T (π s) - T (π t) - (s - t) • (T x₁ - T x₀) = T ((π s - π t) - (s - t) • (x₁ - x₀)) := by
    simp only [map_sub, map_smul]
  rw [h1]
  have h2 : ‖x₁ - x₀‖ ≤ b * ‖T x₁ - T x₀‖ := by rw [← map_sub]; exact hT' _
  calc ‖T ((π s - π t) - (s - t) • (x₁ - x₀))‖ ≤ a * (δ * ‖x₁ - x₀‖ * |s - t|) :=
        (hT _).trans (mul_le_mul_of_nonneg_left (hπ.slope s hs t ht) ha)
    _ ≤ a * (δ * (b * ‖T x₁ - T x₀‖) * |s - t|) := by gcongr
    _ = _ := by ring

/-! ### Slopes along a path -/

omit [NormedSpace ℝ W] in
/-- A local slope bound on `[0,1]` is a global one. -/
theorem lip_of_local {h : ℝ → W} {K : ℝ}
    (hh : ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ s in 𝓝[Icc 0 1] t, ‖h s - h t‖ ≤ K * |s - t|) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖h s - h t‖ ≤ K * |s - t| := by
  have hcont : ContinuousOn h (Icc 0 1) := by
    intro t ht
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun s => K * |s - t|) (𝓝[Icc 0 1] t) (𝓝 0) := by
      have : ContinuousAt (fun s => K * |s - t|) t := by fun_prop
      have h2 := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Icc 0 1))
      simpa using h2
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hh t ht) h1
  -- one direction
  have key : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, t ≤ s → ‖h s - h t‖ ≤ K * (s - t) := by
    intro t ht s hs hts
    let A : Set ℝ := {u | ‖h u - h t‖ ≤ K * (u - t)}
    have hsub : Icc t s ⊆ Icc 0 1 := Icc_subset_Icc ht.1 hs.2
    have hcl : IsClosed (A ∩ Icc t s) := by
      have h1 : ContinuousOn (fun u => ‖h u - h t‖ - K * (u - t)) (Icc t s) := by
        have := (hcont.mono hsub).sub (continuousOn_const (c := h t))
        exact this.norm.sub (Continuous.continuousOn (by fun_prop))
      have h2 := h1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0:ℝ)))
      have h3 : A ∩ Icc t s = Icc t s ∩ (fun u => ‖h u - h t‖ - K * (u - t)) ⁻¹' Iic 0 := by
        ext u; simp only [A, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, sub_nonpos]; tauto
      rw [h3]; exact h2
    have hsubset : Icc t s ⊆ A := by
      refine hcl.Icc_subset_of_forall_exists_gt (by simp [A]) ?_
      rintro u ⟨hu, hu1, hu2⟩ y hy
      have hu01 : u ∈ Icc (0:ℝ) 1 := hsub ⟨hu1, hu2.le⟩
      have h1 := hh u hu01
      have h2 : ∀ᶠ r in 𝓝[>] u, ‖h r - h u‖ ≤ K * |r - u| ∧ r < min y s ∧ u < r := by
        have h3 : (𝓝[>] u) ≤ 𝓝[Icc 0 1] u := by
          rw [← nhdsWithin_Ioo_eq_nhdsGT (hu2.trans_le hs.2)]
          exact nhdsWithin_mono _ fun r hr => ⟨hu01.1.trans hr.1.le, hr.2.le⟩
        exact (h1.filter_mono h3).and (((eventually_lt_nhds (lt_min hy hu2)).filter_mono
          nhdsWithin_le_nhds).and self_mem_nhdsWithin)
      obtain ⟨r, hr1, hr2, hr3⟩ := h2.exists
      refine ⟨r, ?_, hr3, (hr2.trans_le (min_le_left _ _)).le⟩
      show ‖h r - h t‖ ≤ K * (r - t)
      rw [abs_of_pos (sub_pos.2 hr3)] at hr1
      calc ‖h r - h t‖ = ‖(h r - h u) + (h u - h t)‖ := by congr 1; abel
        _ ≤ K * (r - u) + K * (u - t) := (norm_add_le _ _).trans (add_le_add hr1 hu)
        _ = _ := by ring
    exact hsubset (right_mem_Icc.2 hts)
  intro s hs t ht
  rcases le_total t s with h1 | h1
  · rw [abs_of_nonneg (sub_nonneg.2 h1)]; exact key t ht s hs h1
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)]; exact key s hs t ht h1

/-- If `G` has slope close to the linear map `L` at each point of `E`, then `G` composed with a
controlled path is almost uniform. This is (3.1) of the paper. -/
theorem CtrlPath.comp_slope {δ η : ℝ} (hη : 0 ≤ η) {E : Set V} {x₀ x₁ : V} {π : ℝ → V}
    (h : CtrlPath δ E x₀ x₁ π) {G : V → W} {L : V →L[ℝ] W}
    (hG : ∀ x ∈ E, ∀ᶠ y in 𝓝[E] x, ‖G y - G x - L (y - x)‖ ≤ η * ‖y - x‖) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖(G (π s) - G (π t)) - (s - t) • (G (π 1) - G (π 0))‖ ≤
        2 * ((‖L‖ * δ + η * (1 + δ)) * ‖x₁ - x₀‖) * |s - t| := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (‖L‖ * δ + η * (1 + δ)) * ‖x₁ - x₀‖ := ⟨_, rfl⟩
  -- first with the slope `L (x₁ - x₀)`
  have h1 : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖(G (π s) - s • L (x₁ - x₀)) - (G (π t) - t • L (x₁ - x₀))‖ ≤ Λ * |s - t| := by
    refine lip_of_local fun t ht => ?_
    have h2 : Tendsto π (𝓝[Icc 0 1] t) (𝓝[E] (π t)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h.continuousOn t ht)
        (by filter_upwards [self_mem_nhdsWithin] with s hs using h.mem s hs)
    filter_upwards [h2.eventually (hG _ (h.mem t ht)), self_mem_nhdsWithin] with s h3 hs
    have h4 : G (π s) - s • L (x₁ - x₀) - (G (π t) - t • L (x₁ - x₀)) =
        (G (π s) - G (π t) - L (π s - π t)) + L ((π s - π t) - (s - t) • (x₁ - x₀)) := by
      rw [map_sub L (π s - π t), map_smul]; module
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    have h5 := (L.le_opNorm ((π s - π t) - (s - t) • (x₁ - x₀))).trans
      (mul_le_mul_of_nonneg_left (h.slope s hs t ht) (norm_nonneg L))
    have h6 := h3.trans (mul_le_mul_of_nonneg_left (h.dist_le hs ht) hη)
    calc _ ≤ η * ((1 + δ) * ‖x₁ - x₀‖ * |s - t|) + ‖L‖ * (δ * ‖x₁ - x₀‖ * |s - t|) := add_le_add h6 h5
      _ = _ := by rw [hΛ]; ring
  intro s hs t ht
  have h2 := h1 s hs t ht
  have h3 := h1 1 (by simp) 0 (by simp)
  rw [sub_zero, abs_one, mul_one, one_smul, zero_smul, sub_zero] at h3
  rw [← hΛ]
  have h4 : (G (π s) - G (π t)) - (s - t) • (G (π 1) - G (π 0)) =
      ((G (π s) - s • L (x₁ - x₀)) - (G (π t) - t • L (x₁ - x₀))) -
        (s - t) • (G (π 1) - L (x₁ - x₀) - G (π 0)) := by module
  rw [h4]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc _ ≤ Λ * |s - t| + |s - t| * Λ := add_le_add h2 (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
    _ = _ := by ring

/-- **Graphs.** The image of a controlled set under a map with a Lipschitz inverse. -/
theorem PathCtrl.graph {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) {E : Set V} (h : PathCtrl δ E) {G : V → W}
    {L : V →L[ℝ] W} (hG : ∀ x ∈ E, ∀ᶠ y in 𝓝[E] x, ‖G y - G x - L (y - x)‖ ≤ η * ‖y - x‖)
    (hinv : ∀ x ∈ E, ∀ y ∈ E, ‖y - x‖ ≤ ‖G y - G x‖) :
    PathCtrl (2 * (‖L‖ * δ + η * (1 + δ))) (G '' E) := by
  rintro _ ⟨x₀, h₀, rfl⟩ _ ⟨x₁, h₁, rfl⟩
  obtain ⟨π, hπ⟩ := h x₀ h₀ x₁ h₁
  refine ⟨fun τ => G (π τ), by rw [hπ.zero], by rw [hπ.one], fun τ hτ => mem_image_of_mem _ (hπ.mem τ hτ),
    fun s hs t ht => ?_⟩
  have h1 := hπ.comp_slope hη hG s hs t ht
  rw [hπ.zero, hπ.one] at h1
  refine h1.trans ?_
  have h2 := hinv x₀ h₀ x₁ h₁
  have h3 : 0 ≤ ‖L‖ * δ + η * (1 + δ) := by positivity
  calc 2 * ((‖L‖ * δ + η * (1 + δ)) * ‖x₁ - x₀‖) * |s - t|
      ≤ 2 * ((‖L‖ * δ + η * (1 + δ)) * ‖G x₁ - G x₀‖) * |s - t| := by gcongr
    _ = _ := by ring

/-! ### Bands -/

/-- A function that is nonpositive at both ends and almost affine is either nonpositive or has small
slope. -/
theorem active_or {A : ℝ → ℝ} {Λ : ℝ}
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |A s - A t - (s - t) * (A 1 - A 0)| ≤ Λ * |s - t|)
    (h0 : A 0 ≤ 0) (h1 : A 1 ≤ 0) :
    (∀ τ ∈ Icc (0:ℝ) 1, A τ ≤ 0) ∨
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |A s - A t| ≤ 2 * Λ * |s - t| := by
  by_cases hμ : |A 1 - A 0| ≤ Λ
  · right
    intro s hs t ht
    have h2 := h s hs t ht
    calc |A s - A t| = |(A s - A t - (s - t) * (A 1 - A 0)) + (s - t) * (A 1 - A 0)| := by congr 1; ring
      _ ≤ Λ * |s - t| + |s - t| * Λ := by
          refine (abs_add_le _ _).trans (add_le_add h2 ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hμ (abs_nonneg _)
      _ = _ := by ring
  · left
    push Not at hμ
    intro τ hτ
    rcases lt_abs.1 hμ with h2 | h2
    · -- increasing: compare with the right end
      have h3 := (abs_le.1 (h 1 (by simp) τ hτ)).1
      rw [abs_of_nonneg (sub_nonneg.2 hτ.2)] at h3
      nlinarith [hτ.2]
    · have h3 := (abs_le.1 (h τ hτ 0 (by simp))).2
      rw [sub_zero, abs_of_nonneg hτ.1] at h3
      nlinarith [hτ.1]

/-- A Lipschitz function between two obstacles that vanishes at the ends. -/
theorem exists_between_obstacles {A B : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hAB : ∀ τ ∈ Icc (0:ℝ) 1, A τ ≤ B τ)
    (hA : (∀ τ ∈ Icc (0:ℝ) 1, A τ ≤ 0) ∨
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |A s - A t| ≤ K * |s - t|)
    (hB : (∀ τ ∈ Icc (0:ℝ) 1, 0 ≤ B τ) ∨
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |B s - B t| ≤ K * |s - t|)
    (hA0 : A 0 ≤ 0) (hA1 : A 1 ≤ 0) (hB0 : 0 ≤ B 0) (hB1 : 0 ≤ B 1) :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ u 1 = 0 ∧ (∀ τ ∈ Icc (0:ℝ) 1, A τ ≤ u τ ∧ u τ ≤ B τ) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |u s - u t| ≤ K * |s - t| := by
  have hz : ∀ s t : ℝ, |(0:ℝ) - 0| ≤ K * |s - t| := fun s t => by
    rw [sub_zero, abs_zero]; positivity
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact ⟨fun _ => 0, rfl, rfl, fun τ hτ => ⟨hA τ hτ, hB τ hτ⟩, fun s _ t _ => hz s t⟩
  · refine ⟨fun τ => min (B τ) 0, min_eq_right hB0, min_eq_right hB1,
      fun τ hτ => ⟨le_min (hAB τ hτ) (hA τ hτ), min_le_left _ _⟩, fun s hs t ht => ?_⟩
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hB s hs t ht) (hz s t))
  · refine ⟨fun τ => max (A τ) 0, max_eq_right hA0, max_eq_right hA1,
      fun τ hτ => ⟨le_max_left _ _, max_le (hAB τ hτ) (hB τ hτ)⟩, fun s hs t ht => ?_⟩
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hA s hs t ht) (hz s t))
  · refine ⟨fun τ => max (A τ) (min (B τ) 0), ?_, ?_,
      fun τ hτ => ⟨le_max_left _ _, max_le (hAB τ hτ) (min_le_left _ _)⟩, fun s hs t ht => ?_⟩
    · show max (A 0) (min (B 0) 0) = 0
      rw [min_eq_right hB0, max_eq_right hA0]
    · show max (A 1) (min (B 1) 0) = 0
      rw [min_eq_right hB1, max_eq_right hA1]
    · exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hA s hs t ht)
        ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (hB s hs t ht) (hz s t))))

/-- **Bands.** A height function between two moving boundaries `F` and `G` that are almost uniform.
The flags `a`, `b` say which boundaries are finite. -/
theorem exists_band_height {a b : Prop} {F G : ℝ → ℝ} {Λ t₀ t₁ : ℝ} (hΛ : 0 ≤ Λ)
    (hF : a → ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |F s - F t - (s - t) * (F 1 - F 0)| ≤ Λ * |s - t|)
    (hG : b → ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |G s - G t - (s - t) * (G 1 - G 0)| ≤ Λ * |s - t|)
    (hFc : a → ContinuousOn F (Icc 0 1)) (hGc : b → ContinuousOn G (Icc 0 1))
    (hFG : a → b → ∀ τ ∈ Icc (0:ℝ) 1, F τ < G τ)
    (hF0 : a → F 0 < t₀) (hF1 : a → F 1 < t₁) (hG0 : b → t₀ < G 0) (hG1 : b → t₁ < G 1) :
    ∃ h : ℝ → ℝ, h 0 = t₀ ∧ h 1 = t₁ ∧
      (∀ τ ∈ Icc (0:ℝ) 1, (a → F τ < h τ) ∧ (b → h τ < G τ)) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |h s - h t - (s - t) * (t₁ - t₀)| ≤ 2 * Λ * |s - t| := by
  classical
  -- a uniform distance to the boundaries
  obtain ⟨c, hc, hca, hcb, hcc⟩ : ∃ c : ℝ, 0 < c ∧ (a → F 0 + c ≤ t₀ ∧ F 1 + c ≤ t₁) ∧
      (b → t₀ ≤ G 0 - c ∧ t₁ ≤ G 1 - c) ∧ (a → b → ∀ τ ∈ Icc (0:ℝ) 1, F τ + c ≤ G τ - c) := by
    have h1 : ∃ c₁ : ℝ, 0 < c₁ ∧ (a → F 0 + c₁ ≤ t₀ ∧ F 1 + c₁ ≤ t₁) := by
      by_cases ha : a
      · exact ⟨min (t₀ - F 0) (t₁ - F 1), lt_min (sub_pos.2 (hF0 ha)) (sub_pos.2 (hF1 ha)), fun _ =>
          ⟨by linarith [min_le_left (t₀ - F 0) (t₁ - F 1)], by linarith [min_le_right (t₀ - F 0) (t₁ - F 1)]⟩⟩
      · exact ⟨1, one_pos, fun h => absurd h ha⟩
    have h2 : ∃ c₂ : ℝ, 0 < c₂ ∧ (b → t₀ ≤ G 0 - c₂ ∧ t₁ ≤ G 1 - c₂) := by
      by_cases hb : b
      · exact ⟨min (G 0 - t₀) (G 1 - t₁), lt_min (sub_pos.2 (hG0 hb)) (sub_pos.2 (hG1 hb)), fun _ =>
          ⟨by linarith [min_le_left (G 0 - t₀) (G 1 - t₁)], by linarith [min_le_right (G 0 - t₀) (G 1 - t₁)]⟩⟩
      · exact ⟨1, one_pos, fun h => absurd h hb⟩
    have h3 : ∃ c₃ : ℝ, 0 < c₃ ∧ (a → b → ∀ τ ∈ Icc (0:ℝ) 1, F τ + c₃ ≤ G τ - c₃) := by
      by_cases hab : a ∧ b
      · obtain ⟨τ₀, hτ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
          ((hGc hab.2).sub (hFc hab.1))
        refine ⟨(G τ₀ - F τ₀) / 2, by linarith [hFG hab.1 hab.2 τ₀ hτ₀], fun _ _ τ hτ => ?_⟩
        have : G τ₀ - F τ₀ ≤ G τ - F τ := hmin hτ
        linarith
      · exact ⟨1, one_pos, fun h h' => absurd ⟨h, h'⟩ hab⟩
    obtain ⟨c₁, hc₁, H₁⟩ := h1
    obtain ⟨c₂, hc₂, H₂⟩ := h2
    obtain ⟨c₃, hc₃, H₃⟩ := h3
    refine ⟨min c₁ (min c₂ c₃), lt_min hc₁ (lt_min hc₂ hc₃), fun ha => ?_, fun hb => ?_, fun ha hb τ hτ => ?_⟩
    · have := min_le_left c₁ (min c₂ c₃)
      exact ⟨by linarith [(H₁ ha).1], by linarith [(H₁ ha).2]⟩
    · have := (min_le_right c₁ (min c₂ c₃)).trans (min_le_left c₂ c₃)
      exact ⟨by linarith [(H₂ hb).1], by linarith [(H₂ hb).2]⟩
    · have := (min_le_right c₁ (min c₂ c₃)).trans (min_le_right c₂ c₃)
      linarith [H₃ ha hb τ hτ]
  -- the two obstacles relative to the uniform motion
  let ℓ : ℝ → ℝ := fun τ => t₀ + τ * (t₁ - t₀)
  let A₀ : ℝ → ℝ := fun τ => F τ + c - ℓ τ
  let B₀ : ℝ → ℝ := fun τ => G τ - c - ℓ τ
  have hA₀ : a → (∀ τ ∈ Icc (0:ℝ) 1, A₀ τ ≤ 0) ∨
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |A₀ s - A₀ t| ≤ 2 * Λ * |s - t| := fun ha => by
    refine active_or (fun s hs t ht => ?_) ?_ ?_
    · have : A₀ s - A₀ t - (s - t) * (A₀ 1 - A₀ 0) = F s - F t - (s - t) * (F 1 - F 0) := by
        simp only [A₀, ℓ]; ring
      rw [this]; exact hF ha s hs t ht
    · simp only [A₀, ℓ]; linarith [(hca ha).1]
    · simp only [A₀, ℓ]; linarith [(hca ha).2]
  have hB₀ : b → (∀ τ ∈ Icc (0:ℝ) 1, 0 ≤ B₀ τ) ∨
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |B₀ s - B₀ t| ≤ 2 * Λ * |s - t| := fun hb => by
    have := active_or (A := fun τ => -B₀ τ) (Λ := Λ) (fun s hs t ht => ?_) ?_ ?_
    · rcases this with h | h
      · exact Or.inl fun τ hτ => by linarith [h τ hτ]
      · refine Or.inr fun s hs t ht => ?_
        have h1 := h s hs t ht
        rwa [show -B₀ s - -B₀ t = -(B₀ s - B₀ t) by ring, abs_neg] at h1
    · have : -B₀ s - -B₀ t - (s - t) * (-B₀ 1 - -B₀ 0) = -(G s - G t - (s - t) * (G 1 - G 0)) := by
        simp only [B₀, ℓ]; ring
      rw [this, abs_neg]; exact hG hb s hs t ht
    · simp only [B₀, ℓ]; linarith [(hcb hb).1]
    · simp only [B₀, ℓ]; linarith [(hcb hb).2]
  have h2Λ : 0 ≤ 2 * Λ := by linarith
  -- fill in the missing obstacles
  obtain ⟨u, hu0, hu1, hu, hulip⟩ : ∃ u : ℝ → ℝ, u 0 = 0 ∧ u 1 = 0 ∧
      (∀ τ ∈ Icc (0:ℝ) 1, (a → A₀ τ ≤ u τ) ∧ (b → u τ ≤ B₀ τ)) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |u s - u t| ≤ 2 * Λ * |s - t| := by
    by_cases ha : a <;> by_cases hb : b
    · obtain ⟨u, h0, h1, h2, h3⟩ := exists_between_obstacles h2Λ
        (fun τ hτ => by simp only [A₀, B₀]; linarith [hcc ha hb τ hτ]) (hA₀ ha) (hB₀ hb)
        (by simp only [A₀, ℓ]; linarith [(hca ha).1]) (by simp only [A₀, ℓ]; linarith [(hca ha).2])
        (by simp only [B₀, ℓ]; linarith [(hcb hb).1]) (by simp only [B₀, ℓ]; linarith [(hcb hb).2])
      exact ⟨u, h0, h1, fun τ hτ => ⟨fun _ => (h2 τ hτ).1, fun _ => (h2 τ hτ).2⟩, h3⟩
    · obtain ⟨u, h0, h1, h2, h3⟩ := exists_between_obstacles (B := fun τ => max (A₀ τ) 0) h2Λ
        (fun τ _ => le_max_left _ _) (hA₀ ha) (Or.inl fun τ _ => le_max_right _ _)
        (by simp only [A₀, ℓ]; linarith [(hca ha).1]) (by simp only [A₀, ℓ]; linarith [(hca ha).2])
        (le_max_right _ _) (le_max_right _ _)
      exact ⟨u, h0, h1, fun τ hτ => ⟨fun _ => (h2 τ hτ).1, fun h => absurd h hb⟩, h3⟩
    · obtain ⟨u, h0, h1, h2, h3⟩ := exists_between_obstacles (A := fun τ => min (B₀ τ) 0) h2Λ
        (fun τ _ => min_le_left _ _) (Or.inl fun τ _ => min_le_right _ _) (hB₀ hb)
        (min_le_right _ _) (min_le_right _ _)
        (by simp only [B₀, ℓ]; linarith [(hcb hb).1]) (by simp only [B₀, ℓ]; linarith [(hcb hb).2])
      exact ⟨u, h0, h1, fun τ hτ => ⟨fun h => absurd h ha, fun _ => (h2 τ hτ).2⟩, h3⟩
    · exact ⟨fun _ => 0, rfl, rfl, fun τ _ => ⟨fun h => absurd h ha, fun h => absurd h hb⟩,
        fun s _ t _ => by rw [sub_zero, abs_zero]; positivity⟩
  refine ⟨fun τ => ℓ τ + u τ, by simp [ℓ, hu0], by simp [ℓ, hu1], fun τ hτ => ⟨fun ha => ?_, fun hb => ?_⟩,
    fun s hs t ht => ?_⟩
  · have := (hu τ hτ).1 ha
    simp only [A₀] at this
    show F τ < ℓ τ + u τ
    linarith
  · have := (hu τ hτ).2 hb
    simp only [B₀] at this
    show ℓ τ + u τ < G τ
    linarith
  · have : ℓ s + u s - (ℓ t + u t) - (s - t) * (t₁ - t₀) = u s - u t := by simp only [ℓ]; ring
    show |ℓ s + u s - (ℓ t + u t) - (s - t) * (t₁ - t₀)| ≤ _
    rw [this]; exact hulip s hs t ht

/-! ### The derivative of a controlled path -/

/-- A controlled path is Lipschitz, and its velocity is close to the chord almost everywhere. -/
theorem CtrlPath.ae_deriv [FiniteDimensional ℝ V] {δ : ℝ} {E : Set V} {x₀ x₁ : V} {π : ℝ → V}
    (h : CtrlPath δ E x₀ x₁ π) (hδ : 0 ≤ δ) : (∃ K : ℝ≥0, LipschitzOnWith K π (Icc 0 1)) ∧
      ∀ᵐ τ : ℝ, τ ∈ Icc (0:ℝ) 1 → ∃ v, HasDerivAt π v τ ∧ ‖v - (x₁ - x₀)‖ ≤ δ * ‖x₁ - x₀‖ := by
  have hlip : LipschitzOnWith (Real.toNNReal ((1 + δ) * ‖x₁ - x₀‖)) π (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [dist_eq_norm, Real.dist_eq]
    exact (h.dist_le hs ht).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))
  refine ⟨⟨_, hlip⟩, ?_⟩
  have h0 : ∀ᵐ τ : ℝ, τ ≠ 0 := by simp [ae_iff]
  have h1 : ∀ᵐ τ : ℝ, τ ≠ 1 := by simp [ae_iff]
  filter_upwards [hlip.ae_differentiableWithinAt_of_mem_real, h0, h1] with τ hτ h2 h3 hmem
  have hint : Icc (0:ℝ) 1 ∈ 𝓝 τ := Icc_mem_nhds (lt_of_le_of_ne hmem.1 (Ne.symm h2)) (lt_of_le_of_ne hmem.2 h3)
  have hd : HasDerivAt π (deriv π τ) τ := ((hτ hmem).differentiableAt hint).hasDerivAt
  refine ⟨_, hd, ?_⟩
  have h4 : HasDerivAt (fun s => π s - s • (x₁ - x₀)) (deriv π τ - (x₁ - x₀)) τ := by
    simpa using hd.fun_sub ((hasDerivAt_id τ).smul_const (x₁ - x₀))
  refine h4.le_of_lip' (by positivity) ?_
  filter_upwards [hint] with s hs
  have h5 := h.slope s hs τ hmem
  have h6 : π s - s • (x₁ - x₀) - (π τ - τ • (x₁ - x₀)) = (π s - π τ) - (s - τ) • (x₁ - x₀) := by module
  rw [h6, Real.norm_eq_abs]; exact h5

end LinearFlow
