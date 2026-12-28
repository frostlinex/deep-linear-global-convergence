module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Directions transversal to graphs

A direction `v` is transversal to a set `F` near its points with the constant `K` if the
projection along `v` shrinks small differences of points of `F` at most by the factor `K`. For every
nonempty open set `Ω` of directions there are finitely many balls in `Ω` such that any two
differentiable functions have graphs that are transversal to all directions of one of the balls,
with one constant for all functions.
-/

@[expose] public section


open Set Filter Topology

noncomputable section
namespace LinearFlow

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Transversality of `v` to the set `F`, locally at each point of `F`. -/
def LV (v : V) (K : ℝ) (F : Set V) : Prop :=
  ∀ z ∈ F, ∀ᶠ w in 𝓝[F] z, ∀ s : ℝ, ‖w - z‖ ≤ K * ‖w - z - s • v‖

/-- Transversality of `v` to the graph of `f` at the point over `x`. -/
def Tr (v : V × ℝ) (K : ℝ) (f : V → ℝ) (x : V) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ s : ℝ, ‖(y - x, f y - f x)‖ ≤ K * ‖(y - x, f y - f x) - s • v‖

theorem LV.mono {v : V} {K K' : ℝ} {F F' : Set V} (h : LV v K F) (hK : K ≤ K') (hF : F' ⊆ F) :
    LV v K' F' := fun z hz => by
  filter_upwards [(h z (hF hz)).filter_mono (nhdsWithin_mono _ hF)] with w hw s
  exact (hw s).trans (by gcongr)

theorem Tr.mono {v : V × ℝ} {K K' : ℝ} {f : V → ℝ} {x : V} (h : Tr v K f x) (hK : K ≤ K') : Tr v K' f x :=
  Filter.Eventually.mono h fun _ hy s => (hy s).trans (by gcongr)

/-- The part of a graph over a set on which the graph is transversal to `v`. -/
theorem lv_graph {v : V × ℝ} {K : ℝ} {f : V → ℝ} {B : Set V} (h : ∀ x ∈ B, Tr v K f x) :
    LV v K {z : V × ℝ | z.1 ∈ B ∧ z.2 = f z.1} := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have h1 : Tendsto Prod.fst (𝓝[{z : V × ℝ | z.1 ∈ B ∧ z.2 = f z.1}] (x, t)) (𝓝 x) :=
    (continuous_fst.tendsto (x, t)).mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually (h x hx), self_mem_nhdsWithin] with w hw hwF s
  have h2 := hw s
  have h3 : w - (x, t) = (w.1 - x, f w.1 - f x) := by
    ext
    · rfl
    · show w.2 - t = f w.1 - f x
      rw [hwF.2, show t = f x from ht]
  rwa [h3]

/-- Cylinders over transversal sets. -/
theorem lv_cylinder {u : V} (hu : u ≠ 0) (t₀ : ℝ) {K : ℝ} (hK : 0 ≤ K) {F : Set V} (h : LV u K F) :
    LV (u, t₀) (K + 1 + (K + 1) * |t₀| / ‖u‖) {z : V × ℝ | z.1 ∈ F} := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  rintro ⟨x, t⟩ hx
  have h1 : Tendsto Prod.fst (𝓝[{z : V × ℝ | z.1 ∈ F}] (x, t)) (𝓝[F] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_fst.tendsto (x, t)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with z hz using hz)
  filter_upwards [h1.eventually (h x hx)] with w hw s
  have h2 := hw s
  obtain ⟨N, hN⟩ : ∃ N, N = ‖w - (x, t) - s • (u, t₀)‖ := ⟨_, rfl⟩
  have hN1 : ‖w.1 - x - s • u‖ ≤ N := by
    rw [hN]; exact norm_fst_le (w - (x, t) - s • (u, t₀))
  have hN2 : |w.2 - t - s * t₀| ≤ N := by
    rw [hN]; exact norm_snd_le (w - (x, t) - s • (u, t₀))
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN1
  have h3 : ‖w.1 - x‖ ≤ K * N := h2.trans (mul_le_mul_of_nonneg_left hN1 hK)
  have h4 : |s| ≤ (K + 1) * N / ‖u‖ := by
    rw [le_div_iff₀ hu']
    calc |s| * ‖u‖ = ‖s • u‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖(w.1 - x) - (w.1 - x - s • u)‖ := by congr 1; abel
      _ ≤ K * N + N := (norm_sub_le _ _).trans (add_le_add h3 hN1)
      _ = _ := by ring
  have h5 : |w.2 - t| ≤ N + (K + 1) * N / ‖u‖ * |t₀| := by
    calc |w.2 - t| = |(w.2 - t - s * t₀) + s * t₀| := by congr 1; ring
      _ ≤ N + |s| * |t₀| := (abs_add_le _ _).trans (add_le_add hN2 (abs_mul _ _).le)
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
  have h6 : 0 ≤ (K + 1) * |t₀| / ‖u‖ := by positivity
  rw [← hN, Prod.norm_def]
  refine max_le ?_ ?_
  · show ‖w.1 - x‖ ≤ _
    nlinarith
  · show |w.2 - t| ≤ _
    calc |w.2 - t| ≤ _ := h5
      _ = (1 + (K + 1) * |t₀| / ‖u‖) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hN0

/-- The functional whose kernel is the graph of the linear map `w`. -/
def normalForm (w : V →L[ℝ] ℝ) : V × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ V ℝ - w.comp (ContinuousLinearMap.fst ℝ V ℝ)

theorem normalForm_apply (w : V →L[ℝ] ℝ) (z : V × ℝ) : normalForm w z = z.2 - w z.1 := rfl

theorem one_le_norm_normalForm (w : V →L[ℝ] ℝ) : 1 ≤ ‖normalForm w‖ := by
  have h := (normalForm w).le_opNorm (0, 1)
  rw [normalForm_apply] at h
  simpa [Prod.norm_def] using h

/-- Transversality of a differentiable graph. -/
theorem tr_of_normal {f : V → ℝ} {w : V →L[ℝ] ℝ} {x : V} (hf : HasFDerivAt f w x) {v : V × ℝ} {c R : ℝ}
    (hc : 0 < c) (hR : 0 < R) (hv : ‖v‖ ≤ R) (hn : c * ‖normalForm w‖ ≤ |normalForm w v|) :
    Tr v (2 * (1 + R / c)) f x := by
  have h1 := hf.isLittleO.def (show 0 < c / (2 * R) by positivity)
  filter_upwards [h1] with y hy s
  obtain ⟨u, hu⟩ : ∃ u : V × ℝ, u = (y - x, f y - f x) := ⟨_, rfl⟩
  have h2 : |normalForm w u| ≤ c / (2 * R) * ‖u‖ := by
    rw [hu, normalForm_apply]
    exact hy.trans (mul_le_mul_of_nonneg_left (norm_fst_le (y - x, f y - f x)) (by positivity))
  rw [← hu]
  have hφ := one_le_norm_normalForm w
  -- bound for `s`
  have h3 : |s| * c ≤ ‖u - s • v‖ + c / (2 * R) * ‖u‖ := by
    have h4 : |s| * (c * ‖normalForm w‖) ≤ ‖normalForm w‖ * ‖u - s • v‖ + c / (2 * R) * ‖u‖ := by
      calc |s| * (c * ‖normalForm w‖) ≤ |s| * |normalForm w v| := mul_le_mul_of_nonneg_left hn (abs_nonneg _)
        _ = |normalForm w (s • v)| := by rw [map_smul, smul_eq_mul, abs_mul]
        _ = |normalForm w u - normalForm w (u - s • v)| := by rw [← map_sub]; congr 2; abel
        _ ≤ |normalForm w u| + |normalForm w (u - s • v)| := abs_sub _ _
        _ ≤ _ := by
            rw [add_comm]
            exact add_le_add ((Real.norm_eq_abs _).symm.trans_le ((normalForm w).le_opNorm _)) h2
    have h5 : 0 ≤ c / (2 * R) * ‖u‖ := by positivity
    have h6 : 0 ≤ ‖u - s • v‖ := norm_nonneg _
    refine le_of_mul_le_mul_right ?_ (one_pos.trans_le hφ)
    calc |s| * c * ‖normalForm w‖ = |s| * (c * ‖normalForm w‖) := by ring
      _ ≤ _ := h4
      _ ≤ (‖u - s • v‖ + c / (2 * R) * ‖u‖) * ‖normalForm w‖ := by nlinarith
  have h7 : ‖u‖ ≤ ‖u - s • v‖ + |s| * R := by
    calc ‖u‖ = ‖(u - s • v) + s • v‖ := by congr 1; abel
      _ ≤ ‖u - s • v‖ + |s| * ‖v‖ := (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ _ := by gcongr
  have h8 : |s| * R ≤ R / c * ‖u - s • v‖ + ‖u‖ / 2 := by
    calc |s| * R = |s| * c * (R / c) := by field_simp
      _ ≤ (‖u - s • v‖ + c / (2 * R) * ‖u‖) * (R / c) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by field_simp
  linarith

theorem dense_ne_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ν : W →L[ℝ] ℝ} (hν : ν ≠ 0) :
    Dense {v | ν v ≠ 0} := by
  have h1 : interior {v | ν v = 0} = ∅ := by
    by_contra h
    have h2 : (LinearMap.ker (ν : W →ₗ[ℝ] ℝ)) = ⊤ :=
      Submodule.eq_top_of_nonempty_interior' _ (ne_empty_iff_nonempty.1 h)
    refine hν (ContinuousLinearMap.ext fun v => ?_)
    have : v ∈ LinearMap.ker (ν : W →ₗ[ℝ] ℝ) := h2 ▸ Submodule.mem_top
    exact this
  exact interior_eq_empty_iff_dense_compl.1 h1

/-- **Classes of directions.** -/
theorem exists_direction_classes [FiniteDimensional ℝ V] {Ω : Set (V × ℝ)} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) :
    ∃ (ι : Type) (_ : Finite ι) (c : ι → V × ℝ) (ρ : ι → ℝ) (K : ℝ), 0 ≤ K ∧
      (∀ i, 0 < ρ i ∧ Metric.ball (c i) (ρ i) ⊆ Ω) ∧
      ∀ (f₁ f₂ : V → ℝ) (x : V), DifferentiableAt ℝ f₁ x → DifferentiableAt ℝ f₂ x →
        ∃ i, ∀ v ∈ Metric.ball (c i) (ρ i), Tr v K f₁ x ∧ Tr v K f₂ x := by
  obtain ⟨c₀, hc₀⟩ := hne
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hΩ c₀ hc₀
  let R : ℝ := ‖c₀‖ + r₀
  have hR : 0 < R := by positivity
  let N : Set (V × ℝ →L[ℝ] ℝ) := Metric.sphere 0 1
  have hN : IsCompact (N ×ˢ N) := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  -- a direction for each pair of normals
  have hex : ∀ q ∈ N ×ˢ N, ∃ (v₀ : V × ℝ) (δ ρ : ℝ), 0 < δ ∧ 0 < ρ ∧ ρ ≤ δ ∧
      Metric.ball v₀ ρ ⊆ Metric.ball c₀ r₀ ∧ 4 * δ ≤ |q.1 v₀| ∧ 4 * δ ≤ |q.2 v₀| := by
    rintro ⟨ν₁, ν₂⟩ ⟨h1, h2⟩
    have hν : ∀ ν ∈ N, ν ≠ 0 := fun ν hν h => by
      have : ‖ν‖ = 1 := mem_sphere_zero_iff_norm.1 hν
      rw [h, norm_zero] at this; exact zero_ne_one this
    have h3 : Dense ({v | ν₁ v ≠ 0} ∩ {v | ν₂ v ≠ 0}) :=
      (dense_ne_zero (hν _ h1)).inter_of_isOpen_right (dense_ne_zero (hν _ h2))
        (isOpen_ne_fun ν₂.continuous continuous_const)
    obtain ⟨v₀, hv₀, h4, h5⟩ := h3.inter_open_nonempty _ Metric.isOpen_ball ⟨c₀, Metric.mem_ball_self hr₀⟩
    have hδ : 0 < min |ν₁ v₀| |ν₂ v₀| / 4 := by
      have := lt_min (abs_pos.2 h4) (abs_pos.2 h5); positivity
    obtain ⟨ρ', hρ', hb⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball v₀ hv₀
    refine ⟨v₀, min |ν₁ v₀| |ν₂ v₀| / 4, min ρ' (min |ν₁ v₀| |ν₂ v₀| / 4), hδ, lt_min hρ' hδ, min_le_right _ _,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hb, ?_, ?_⟩
    · linarith [min_le_left |ν₁ v₀| |ν₂ v₀|]
    · linarith [min_le_right |ν₁ v₀| |ν₂ v₀|]
  choose! v₀ δ ρ hδ hρ hρδ hsub hq1 hq2 using hex
  let U : (V × ℝ →L[ℝ] ℝ) × (V × ℝ →L[ℝ] ℝ) → Set ((V × ℝ →L[ℝ] ℝ) × (V × ℝ →L[ℝ] ℝ)) := fun q =>
    Metric.ball q (δ q / R)
  obtain ⟨t, ht, hcov⟩ := hN.elim_nhds_subcover U fun q hq => Metric.ball_mem_nhds q (div_pos (hδ q hq) hR)
  let e : ((Fin t.card)) ≃ t := t.equivFin.symm
  have hmem : ∀ i, (e i).1 ∈ N ×ˢ N := fun i => ht _ (e i).2
  let K : ℝ := ∑ i, 2 * (1 + R / (2 * δ (e i).1))
  have hKi : ∀ i, 0 ≤ 2 * (1 + R / (2 * δ (e i).1)) := fun i => by have := hδ _ (hmem i); positivity
  refine ⟨Fin t.card, inferInstance, fun i => v₀ (e i).1, fun i => ρ (e i).1, K, Finset.sum_nonneg fun i _ => hKi i,
    fun i => ⟨hρ _ (hmem i), (hsub _ (hmem i)).trans hball⟩, fun f₁ f₂ x h1 h2 => ?_⟩
  -- the normals of the two graphs
  let nu : (V →L[ℝ] ℝ) → V × ℝ →L[ℝ] ℝ := fun w => ‖normalForm w‖⁻¹ • normalForm w
  have hpos : ∀ w : V →L[ℝ] ℝ, 0 < ‖normalForm w‖ := fun w => one_pos.trans_le (one_le_norm_normalForm w)
  have hnu : ∀ w, nu w ∈ N := fun w => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos w).ne']
  obtain ⟨q, hqt, hq⟩ := mem_iUnion₂.1 (hcov (show (nu (fderiv ℝ f₁ x), nu (fderiv ℝ f₂ x)) ∈ N ×ˢ N from
    ⟨hnu _, hnu _⟩))
  refine ⟨e.symm ⟨q, hqt⟩, fun v hv => ?_⟩
  simp only [Equiv.apply_symm_apply] at hv
  have hqN := ht q hqt
  have hvR : ‖v‖ ≤ R := by
    have h3 := hsub q hqN hv
    have h4 : ‖v - c₀‖ < r₀ := by rwa [Metric.mem_ball, dist_eq_norm] at h3
    calc ‖v‖ = ‖c₀ + (v - c₀)‖ := by congr 1; abel
      _ ≤ ‖c₀‖ + ‖v - c₀‖ := norm_add_le _ _
      _ ≤ R := add_le_add le_rfl h4.le
  have hv₀R : ‖v₀ q‖ ≤ R := by
    have h3 := hsub q hqN (Metric.mem_ball_self (hρ q hqN))
    have h4 : ‖v₀ q - c₀‖ < r₀ := by rwa [Metric.mem_ball, dist_eq_norm] at h3
    calc ‖v₀ q‖ = ‖c₀ + (v₀ q - c₀)‖ := by congr 1; abel
      _ ≤ ‖c₀‖ + ‖v₀ q - c₀‖ := norm_add_le _ _
      _ ≤ R := add_le_add le_rfl h4.le
  -- one graph
  have key : ∀ (f : V → ℝ) (μ : V × ℝ →L[ℝ] ℝ), DifferentiableAt ℝ f x → 4 * δ q ≤ |μ (v₀ q)| →
      ‖nu (fderiv ℝ f x) - μ‖ < δ q / R → Tr v K f x := by
    intro f μ hf h3 h4
    have hδq := hδ q hqN
    have h5 : 2 * δ q ≤ |nu (fderiv ℝ f x) v| := by
      have h6 : |(nu (fderiv ℝ f x) - μ) (v₀ q)| ≤ δ q := by
        calc |(nu (fderiv ℝ f x) - μ) (v₀ q)| ≤ ‖nu (fderiv ℝ f x) - μ‖ * ‖v₀ q‖ :=
              (Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _)
          _ ≤ δ q / R * R := mul_le_mul h4.le hv₀R (norm_nonneg _) (by positivity)
          _ = δ q := by field_simp
      have h7 : |nu (fderiv ℝ f x) (v - v₀ q)| ≤ δ q := by
        have h8 : ‖v - v₀ q‖ < ρ q := by rwa [Metric.mem_ball, dist_eq_norm] at hv
        calc |nu (fderiv ℝ f x) (v - v₀ q)| ≤ ‖nu (fderiv ℝ f x)‖ * ‖v - v₀ q‖ :=
              (nu (fderiv ℝ f x)).le_opNorm (v - v₀ q)
          _ = ‖v - v₀ q‖ := by rw [mem_sphere_zero_iff_norm.1 (hnu _), one_mul]
          _ ≤ δ q := h8.le.trans (hρδ q hqN)
      have h9 : μ (v₀ q) = nu (fderiv ℝ f x) v - (nu (fderiv ℝ f x) - μ) (v₀ q) -
          nu (fderiv ℝ f x) (v - v₀ q) := by
        rw [_root_.sub_apply, map_sub]; ring
      rw [h9] at h3
      have h10 := (abs_sub (nu (fderiv ℝ f x) v - (nu (fderiv ℝ f x) - μ) (v₀ q))
        (nu (fderiv ℝ f x) (v - v₀ q))).trans (add_le_add (abs_sub _ _) le_rfl)
      linarith
    have h6 : 2 * δ q * ‖normalForm (fderiv ℝ f x)‖ ≤ |normalForm (fderiv ℝ f x) v| := by
      have h7 : nu (fderiv ℝ f x) v = ‖normalForm (fderiv ℝ f x)‖⁻¹ * normalForm (fderiv ℝ f x) v := rfl
      rw [h7, abs_mul, abs_inv, abs_norm, ← div_eq_inv_mul, le_div_iff₀ (hpos _)] at h5
      exact h5
    refine (tr_of_normal hf.hasFDerivAt (by linarith : 0 < 2 * δ q) hR hvR h6).mono ?_
    have h8 := Finset.single_le_sum (f := fun i => 2 * (1 + R / (2 * δ (e i).1))) (fun i _ => hKi i)
      (Finset.mem_univ (e.symm ⟨q, hqt⟩))
    simpa using h8
  have h3 : dist (nu (fderiv ℝ f₁ x), nu (fderiv ℝ f₂ x)) q < δ q / R := hq
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at h3
  exact ⟨key f₁ q.1 h1 (hq1 q hqN) h3.1, key f₂ q.2 h2 (hq2 q hqN) h3.2⟩

end LinearFlow
