module

public import LinearFlow.Geometry.DirCover
public import LinearFlow.Geometry.Ctrl
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Controlled pieces of open families

If every definable family in `ℝⁿ` is a finite union of families with controlled fibres, then every
definable family of open subsets of `ℝⁿ⁺¹` has this property up to sets with empty interior.
-/

@[expose] public section


open Set WithLp Filter Topology
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

/-- Lemma 3.1 for the space `V`, with a finite cover: every definable family is a finite union of
definable families whose fibres are `δ`-controlled. -/
def CtrlCover (S : OMinimal) (V : Type) [Coord V] [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∀ (X : Type) [Coord X] (A : X × V → Prop), DefP S A → ∀ δ : ℝ, 0 < δ →
    ∃ (ι : Type) (_ : Finite ι) (Q : ι → X × V → Prop),
      (∀ i, DefP S (Q i) ∧ ∀ e, PathCtrl δ {x | Q i (e, x)}) ∧ ∀ z, A z ↔ ∃ i, Q i z

/-- The same for open families, up to sets with empty interior. -/
def OpenCtrl (S : OMinimal) (V : Type) [Coord V] [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∀ (X : Type) [Coord X] (U : X × V → Prop), DefP S U → (∀ e, IsOpen {x | U (e, x)}) → ∀ δ : ℝ, 0 < δ →
    ∃ (ι : Type) (_ : Finite ι) (Q : ι → X × V → Prop),
      (∀ i, DefP S (Q i) ∧ (∀ e, PathCtrl δ {x | Q i (e, x)}) ∧ ∀ z, Q i z → U z) ∧
      ∀ e, interior {x | U (e, x) ∧ ¬ ∃ i, Q i (e, x)} = ∅

variable {S : OMinimal}

section transfer
variable {V V' : Type} [Coord V] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Coord V'] [NormedAddCommGroup V'] [NormedSpace ℝ V']

omit [Coord V] [Coord V'] in
/-- Controlled sets under a linear isomorphism. -/
theorem PathCtrl.preimage_equiv {δ : ℝ} (hδ : 0 < δ) (L : V ≃L[ℝ] V') :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ E : Set V, PathCtrl δ' E → PathCtrl δ (L.symm ⁻¹' E) := by
  let M : ℝ := ‖(L : V →L[ℝ] V')‖ * ‖(L.symm : V' →L[ℝ] V)‖
  have hM : 0 ≤ M := by positivity
  refine ⟨δ / (M + 1), by positivity, fun E hE => ?_⟩
  have h1 := hE.image (δ := δ / (M + 1)) (by positivity) (norm_nonneg (L : V →L[ℝ] V'))
    (L : V →L[ℝ] V').toLinearMap (b := ‖(L.symm : V' →L[ℝ] V)‖)
    (fun v => (L : V →L[ℝ] V').le_opNorm v) (fun v => by
      have := (L.symm : V' →L[ℝ] V).le_opNorm (L v)
      simpa using this)
  have h2 : (L : V →L[ℝ] V').toLinearMap '' E = L.symm ⁻¹' E := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      show L.symm (L x) ∈ E
      rwa [L.symm_apply_apply]
    · intro hy; exact ⟨L.symm y, hy, L.apply_symm_apply y⟩
  rw [h2] at h1
  refine h1.mono ?_
  calc M * (δ / (M + 1)) = δ * (M / (M + 1)) := by ring
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hδ.le
    _ = δ := mul_one δ

theorem OpenCtrl.transfer (h : OpenCtrl S V) (L : V ≃L[ℝ] V') (hL : Dfn S L) (hL' : Dfn S L.symm) :
    OpenCtrl S V' := by
  intro X _ U hU ho δ hδ
  obtain ⟨δ', hδ', hctrl⟩ := PathCtrl.preimage_equiv hδ L
  obtain ⟨ι, _, Q, hQ, hthin⟩ := h X (fun z => U (z.1, L z.2))
    (hU.comp (f := fun z : X × V => (z.1, L z.2)) (Dfn.prodMk Dfn.fst (hL.comp Dfn.snd)))
    (fun e => (ho e).preimage L.continuous) δ' hδ'
  refine ⟨ι, inferInstance, fun i z => Q i (z.1, L.symm z.2), fun i => ⟨?_, fun e => hctrl _ ((hQ i).2.1 e),
    fun z hz => ?_⟩, fun e => ?_⟩
  · exact (hQ i).1.comp (f := fun z : X × V' => (z.1, L.symm z.2)) (Dfn.prodMk Dfn.fst (hL'.comp Dfn.snd))
  · have := (hQ i).2.2 _ hz
    simpa using this
  · have h1 : {x | U (e, x) ∧ ¬ ∃ i, Q i (e, L.symm x)} =
        L.symm ⁻¹' {x | U (e, L x) ∧ ¬ ∃ i, Q i (e, x)} := by
      ext x; simp
    rw [h1]
    have h3 : interior (L.symm ⁻¹' {x | U (e, L x) ∧ ¬ ∃ i, Q i (e, x)}) =
      L.symm ⁻¹' interior {x | U (e, L x) ∧ ¬ ∃ i, Q i (e, x)} :=
      (L.symm.toHomeomorph.preimage_interior {x | U (e, L x) ∧ ¬ ∃ i, Q i (e, x)}).symm
    rw [h3, hthin e, preimage_empty]

end transfer

/-! ### Slopes -/

/-- `h` has slope close to `u` at `x`. -/
def SlopeAt {n : ℕ} (h : Point n → ℝ) (u : Point n) (η : ℝ) (x : Point n) : Prop :=
  ∀ᶠ y in 𝓝 x, |h y - h x - ⟪u, y - x⟫| ≤ η * ‖y - x‖

theorem DefP.slopeAt {X : Type*} [Coord X] {n : ℕ} {f : X × Point n → ℝ} (hf : Dfn S f) (u : Point n) (η : ℝ) :
    DefP S fun z : X × Point n => SlopeAt (fun x => f (z.1, x)) u η z.2 :=
  DefP.eventually (P := fun (e : X) (x y : Point n) =>
    |f (e, y) - f (e, x) - ⟪u, y - x⟫| ≤ η * ‖y - x‖) (DefP.le (by fun_prop) (by fun_prop))

/-- A finite net in a ball. -/
theorem exists_net (n : ℕ) (K : ℝ) (hK : 0 ≤ K) {η : ℝ} (hη : 0 < η) :
    ∃ (κ : Type) (_ : Finite κ) (_ : Nonempty κ) (u : κ → Point n), (∀ k, ‖u k‖ ≤ K) ∧
      ∀ v : Point n, ‖v‖ ≤ K → ∃ k, ‖v - u k‖ ≤ η := by
  obtain ⟨t, ht, htf, hcov⟩ := (isCompact_closedBall (0 : Point n) K).finite_cover_balls hη
  have : Finite t := htf
  have h0 : ∀ v : Point n, ‖v‖ ≤ K → ∃ k : t, ‖v - k.1‖ ≤ η := fun v hv => by
    obtain ⟨u, hu, hd⟩ := mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hv))
    rw [Metric.mem_ball, dist_eq_norm] at hd
    exact ⟨⟨u, hu⟩, hd.le⟩
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin t
  obtain ⟨k₀, -⟩ := h0 0 (by simpa using hK)
  refine ⟨Fin N, inferInstance, ⟨e k₀⟩, fun k => (e.symm k).1,
    fun k => mem_closedBall_zero_iff.1 (ht (e.symm k).2), fun v hv => ?_⟩
  obtain ⟨k, hk⟩ := h0 v hv
  exact ⟨e k, by simpa using hk⟩

/-- A differentiable function whose graph lies in a set that is transversal to the vertical direction
has a slope close to one of finitely many vectors. -/
theorem slopeAt_of_lv {n : ℕ} {h : Point n → ℝ} {F : Set (Point n × ℝ)} {K v₂ : ℝ} (hK : 0 ≤ K) (hv : v₂ ≠ 0)
    (hF : LV ((0 : Point n), v₂) K F) {G : Set (Point n)} (hG : IsOpen G) (hGF : ∀ x ∈ G, (x, h x) ∈ F)
    {x : Point n} (hx : x ∈ G) (hd : DifferentiableAt ℝ h x) {κ : Type} {u : κ → Point n} {η : ℝ} (hη : 0 < η)
    (hu : ∀ v : Point n, ‖v‖ ≤ K → ∃ k, ‖v - u k‖ ≤ η / 2) : ∃ k, SlopeAt h (u k) η x := by
  -- the derivative is bounded by `K`
  have h1 : ∀ᶠ y in 𝓝 x, ‖h y - h x‖ ≤ K * ‖y - x‖ := by
    have h2 : Tendsto (fun y => (y, h y)) (𝓝 x) (𝓝[F] (x, h x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuousAt_id.prodMk hd.continuousAt)
        (by filter_upwards [hG.mem_nhds hx] with y hy using hGF y hy)
    filter_upwards [h2.eventually (hF _ (hGF x hx))] with y hy
    have h3 := hy ((h y - h x) / v₂)
    have h4 : (y, h y) - (x, h x) - ((h y - h x) / v₂) • ((0 : Point n), v₂) = (y - x, 0) := by
      ext i
      · simp
      · show h y - h x - (h y - h x) / v₂ * v₂ = 0
        field_simp; ring
    rw [h4] at h3
    have h5 : ‖(y - x, (0:ℝ))‖ = ‖y - x‖ := by rw [Prod.norm_def]; simp
    rw [h5] at h3
    exact (norm_snd_le ((y, h y) - (x, h x))).trans h3
  have h2 : ‖fderiv ℝ h x‖ ≤ K := hd.hasFDerivAt.le_of_lip' hK h1
  let u₀ : Point n := (InnerProductSpace.toDual ℝ (Point n)).symm (fderiv ℝ h x)
  have hu₀ : ‖u₀‖ ≤ K := by rw [LinearIsometryEquiv.norm_map]; exact h2
  obtain ⟨k, hk⟩ := hu u₀ hu₀
  refine ⟨k, ?_⟩
  filter_upwards [hd.hasFDerivAt.isLittleO.def (half_pos hη)] with y hy
  have h3 : fderiv ℝ h x (y - x) = ⟪u₀, y - x⟫ := (InnerProductSpace.toDual_symm_apply).symm
  rw [h3, Real.norm_eq_abs] at hy
  calc |h y - h x - ⟪u k, y - x⟫| = |(h y - h x - ⟪u₀, y - x⟫) + ⟪u₀ - u k, y - x⟫| := by
        rw [inner_sub_left]; congr 1; ring
    _ ≤ η / 2 * ‖y - x‖ + η / 2 * ‖y - x‖ := by
        refine (abs_add_le _ _).trans (add_le_add hy ((abs_real_inner_le_norm _ _).trans ?_))
        exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    _ = _ := by ring

/-- Bands over a controlled base between functions with almost constant slope are controlled. -/
theorem ctrl_band {n : ℕ} {E : Set (Point n)} {a b : Prop} {f g : Point n → ℝ} {u₁ u₂ : Point n}
    {K η δ₁ δ : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η) (hδ₁ : 0 ≤ δ₁) (hE : PathCtrl δ₁ E) (h1 : ‖u₁‖ ≤ K) (h2 : ‖u₂‖ ≤ K)
    (hf : a → ∀ x ∈ E, SlopeAt f u₁ η x) (hg : b → ∀ x ∈ E, SlopeAt g u₂ η x)
    (hfg : a → b → ∀ x ∈ E, f x < g x) (hδ : δ₁ ≤ δ) (hδ' : 4 * (K * δ₁ + η * (1 + δ₁)) ≤ δ) :
    PathCtrl δ {z : Point n × ℝ | z.1 ∈ E ∧ (a → f z.1 < z.2) ∧ (b → z.2 < g z.1)} := by
  rintro ⟨x₀, t₀⟩ ⟨hx₀, ha₀, hb₀⟩ ⟨x₁, t₁⟩ ⟨hx₁, ha₁, hb₁⟩
  obtain ⟨π, hπ⟩ := hE x₀ hx₀ x₁ hx₁
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 2 * ((K * δ₁ + η * (1 + δ₁)) * ‖x₁ - x₀‖) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have key : ∀ (h : Point n → ℝ) (u : Point n), ‖u‖ ≤ K → (∀ x ∈ E, SlopeAt h u η x) →
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        |h (π s) - h (π t) - (s - t) * (h (π 1) - h (π 0))| ≤ Λ * |s - t| := by
    intro h u hu hs s hs' t ht
    have h3 := hπ.comp_slope hη (G := h) (L := innerSL ℝ u)
      (fun x hx => (hs x hx).filter_mono nhdsWithin_le_nhds) s hs' t ht
    have h4 : ‖innerSL ℝ u‖ ≤ K := by rwa [innerSL_apply_norm]
    refine h3.trans ?_
    rw [hΛ]
    gcongr
  have hcont : ∀ (h : Point n → ℝ), (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      |h (π s) - h (π t) - (s - t) * (h (π 1) - h (π 0))| ≤ Λ * |s - t|) →
      ContinuousOn (fun τ => h (π τ)) (Icc 0 1) := by
    intro h hh
    have : LipschitzOnWith (Real.toNNReal (Λ + |h (π 1) - h (π 0)|)) (fun τ => h (π τ)) (Icc 0 1) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      calc |h (π s) - h (π t)| = |(h (π s) - h (π t) - (s - t) * (h (π 1) - h (π 0))) +
            (s - t) * (h (π 1) - h (π 0))| := by congr 1; ring
        _ ≤ Λ * |s - t| + |s - t| * |h (π 1) - h (π 0)| :=
            (abs_add_le _ _).trans (add_le_add (hh s hs t ht) (abs_mul _ _).le)
        _ = _ := by ring
    exact this.continuousOn
  obtain ⟨h, hh0, hh1, hhm, hhs⟩ := exists_band_height (a := a) (b := b) (F := fun τ => f (π τ))
    (G := fun τ => g (π τ)) (t₀ := t₀) (t₁ := t₁) hΛ0 (fun ha => key f u₁ h1 (hf ha))
    (fun hb => key g u₂ h2 (hg hb)) (fun ha => hcont f (key f u₁ h1 (hf ha)))
    (fun hb => hcont g (key g u₂ h2 (hg hb))) (fun ha hb τ hτ => hfg ha hb _ (hπ.mem τ hτ))
    (fun ha => by rw [hπ.zero]; exact ha₀ ha) (fun ha => by rw [hπ.one]; exact ha₁ ha)
    (fun hb => by rw [hπ.zero]; exact hb₀ hb) (fun hb => by rw [hπ.one]; exact hb₁ hb)
  refine ⟨fun τ => (π τ, h τ), by rw [hπ.zero, hh0], by rw [hπ.one, hh1],
    fun τ hτ => ⟨hπ.mem τ hτ, hhm τ hτ⟩, fun s hs t ht => ?_⟩
  have h3 : ((π s, h s) - (π t, h t) - (s - t) • ((x₁, t₁) - (x₀, t₀)) : Point n × ℝ) =
      ((π s - π t) - (s - t) • (x₁ - x₀), h s - h t - (s - t) * (t₁ - t₀)) := rfl
  have h4 : ‖x₁ - x₀‖ ≤ ‖((x₁, t₁) - (x₀, t₀) : Point n × ℝ)‖ := norm_fst_le ((x₁, t₁) - (x₀, t₀) : Point n × ℝ)
  have hδ0 : 0 ≤ δ := hδ₁.trans hδ
  rw [h3, Prod.norm_def]
  refine max_le ?_ ?_
  · refine (hπ.slope s hs t ht).trans ?_
    gcongr
  · refine (hhs s hs t ht).trans ?_
    calc 2 * Λ * |s - t| = 4 * (K * δ₁ + η * (1 + δ₁)) * ‖x₁ - x₀‖ * |s - t| := by rw [hΛ]; ring
      _ ≤ _ := by gcongr

/-- Open families whose frontiers are transversal to the vertical direction. -/
theorem openCtrl_vertical {n : ℕ} (h : CtrlCover S (Point n)) {X : Type} [Coord X] {U : X × (Point n × ℝ) → Prop}
    (hU : DefP S U) (ho : ∀ e, IsOpen {x | U (e, x)}) {v₂ : ℝ} (hv : v₂ ≠ 0)
    (hdir : Directed S U ((0 : Point n), v₂)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Finite ι) (Q : ι → X × (Point n × ℝ) → Prop),
      (∀ i, DefP S (Q i) ∧ (∀ e, PathCtrl δ {x | Q i (e, x)}) ∧ ∀ z, Q i z → U z) ∧
      ∀ e, interior {x | U (e, x) ∧ ¬ ∃ i, Q i (e, x)} = ∅ := by
  classical
  obtain ⟨ιF, _, F, K, hK, hF, hfr, hLV⟩ := hdir
  obtain ⟨ι, _, a, b, D, f, g, hdef, hmem, hprop⟩ := exists_intervals (Y := X × Point n)
    (U := fun q => U (q.1.1, (q.1.2, q.2)))
    (hU.comp (f := fun q : (X × Point n) × ℝ => (q.1.1, (q.1.2, q.2))) (by fun_prop))
    (fun y => (ho y.1).preimage (Continuous.prodMk_right y.2))
  have hfd := fun i => (hdef i).2.1
  have hgd := fun i => (hdef i).2.2
  -- the graphs of the finite boundaries lie in the frontier
  have hfrf : ∀ i e x, D i (e, x) → a i → (x, f i (e, x)) ∈ frontier {z | U (e, z)} := by
    intro i e x hD ha
    obtain ⟨⟨t, ht1, ht2⟩, hn, -⟩ := hprop i (e, x) hD
    rw [(ho e).frontier_eq]
    refine ⟨?_, hn ha⟩
    have h1 : Tendsto (fun s : ℝ => (x, s)) (𝓝[>] (f i (e, x))) (𝓝 (x, f i (e, x))) :=
      ((Continuous.prodMk_right x).tendsto _).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT (ht1 ha)] with s hs
    exact (hmem (e, x) s).2 ⟨i, hD, fun _ => hs.1, fun hb => hs.2.trans (ht2 hb)⟩
  have hfrg : ∀ i e x, D i (e, x) → b i → (x, g i (e, x)) ∈ frontier {z | U (e, z)} := by
    intro i e x hD hb
    obtain ⟨⟨t, ht1, ht2⟩, -, hn⟩ := hprop i (e, x) hD
    rw [(ho e).frontier_eq]
    refine ⟨?_, hn hb⟩
    have h1 : Tendsto (fun s : ℝ => (x, s)) (𝓝[<] (g i (e, x))) (𝓝 (x, g i (e, x))) :=
      ((Continuous.prodMk_right x).tendsto _).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT (ht2 hb)] with s hs
    exact (hmem (e, x) s).2 ⟨i, hD, fun ha => (ht1 ha).trans hs.1, fun _ => hs.2⟩
  -- the parameters
  let η : ℝ := δ / 16
  have hη : 0 < η := by positivity
  let δ₁ : ℝ := min 1 (min δ (δ / (8 * (K + 1))))
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₁1 : δ₁ ≤ 1 := min_le_left _ _
  have hδ₁δ : δ₁ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hKδ₁ : 4 * (K * δ₁ + η * (1 + δ₁)) ≤ δ := by
    have h1 : (K + 1) * δ₁ ≤ δ / 8 := by
      calc (K + 1) * δ₁ ≤ (K + 1) * (δ / (8 * (K + 1))) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
        _ = δ / 8 := by field_simp
    have h2 : η * (1 + δ₁) ≤ δ / 8 := by simp only [η]; nlinarith
    nlinarith
  obtain ⟨κ, _, _, u, huK, hu⟩ := exists_net n K hK (half_pos hη)
  -- the base families
  let B : ι → κ × κ → X × Point n → Prop := fun i k y => D i y ∧
    (a i → SlopeAt (fun x => f i (y.1, x)) (u k.1) η y.2) ∧
    (b i → SlopeAt (fun x => g i (y.1, x)) (u k.2) η y.2)
  have hB : ∀ i k, DefP S (B i k) := fun i k =>
    (hdef i).1.and (((DefP.const S _).imp (DefP.slopeAt (hfd i) _ _)).and
      ((DefP.const S _).imp (DefP.slopeAt (hgd i) _ _)))
  choose J hJ P hP hPB using fun i k => h X (B i k) (hB i k) δ₁ hδ₁
  refine ⟨Σ i, Σ k, J i k, inferInstance, fun j z => P j.1 j.2.1 j.2.2 (z.1, z.2.1) ∧
    (a j.1 → f j.1 (z.1, z.2.1) < z.2.2) ∧ (b j.1 → z.2.2 < g j.1 (z.1, z.2.1)), ?_, fun e => ?_⟩
  · rintro ⟨i, k, l⟩
    have hfd' := hfd i
    have hgd' := hgd i
    have hPB' : ∀ y, P i k l y → B i k y := fun y hy => (hPB i k y).2 ⟨l, hy⟩
    refine ⟨?_, fun e => ?_, ?_⟩
    · exact ((hP i k l).1.comp (f := fun z : X × (Point n × ℝ) => (z.1, z.2.1)) (by fun_prop)).and
        (((DefP.const S _).imp (DefP.lt (by fun_prop) (by fun_prop))).and
          ((DefP.const S _).imp (DefP.lt (by fun_prop) (by fun_prop))))
    · exact ctrl_band (E := {x | P i k l (e, x)}) (f := fun x => f i (e, x)) (g := fun x => g i (e, x)) hK hη.le
        hδ₁.le ((hP i k l).2 e) (huK k.1) (huK k.2) (fun ha x hx => (hPB' _ hx).2.1 ha)
        (fun hb x hx => (hPB' _ hx).2.2 hb) (fun ha hb x hx => by
          obtain ⟨⟨t, h1, h2⟩, -⟩ := hprop i (e, x) (hPB' _ hx).1
          exact (h1 ha).trans (h2 hb)) hδ₁δ hKδ₁
    · rintro ⟨e, x, s⟩ ⟨h1, h2, h3⟩
      exact (hmem (e, x) s).2 ⟨i, (hPB' _ h1).1, h2, h3⟩
  · -- the remainder
    let E : ι → Set (Point n) := fun i => {x | D i (e, x) ∧ ¬ ∃ k, B i k (e, x)}
    have hEdef : ∀ i, S.DefSet (E i) := fun i => ((hdef i).1.and (DefP.exists_fin fun k => hB i k).not).fiber e
    have hEthin : ∀ i, interior (E i) = ∅ := by
      intro i
      by_contra hcon
      obtain ⟨V, hVo, hVd, hVs⟩ := exists_dense_smooth_fin (S := S) (ι := Bool)
        (f := fun s x => if s then f i (e, x) else g i (e, x)) (by
          intro s
          cases s
          · exact (hgd i).comp (f := fun x : Point n => (e, x)) (by fun_prop)
          · exact (hfd i).comp (f := fun x : Point n => (e, x)) (by fun_prop))
      have hdiff : ∀ x ∈ V, DifferentiableAt ℝ (fun x => f i (e, x)) x ∧
          DifferentiableAt ℝ (fun x => g i (e, x)) x := fun x hx =>
        ⟨((hVs true).contDiffAt (hVo.mem_nhds hx)).differentiableAt one_ne_zero,
          ((hVs false).contDiffAt (hVo.mem_nhds hx)).differentiableAt one_ne_zero⟩
      have hG₀ := hVd.inter_open_nonempty _ isOpen_interior (ne_empty_iff_nonempty.1 hcon)
      -- shrink the open set until each finite boundary graph lies in one face
      have shrink : ∀ (c : Prop) (φ : Point n → ℝ), Dfn S φ →
          (∀ x, D i (e, x) → c → (x, φ x) ∈ frontier {z | U (e, z)}) → ∀ G : Set (Point n), IsOpen G → G.Nonempty →
          G ⊆ interior (E i) ∩ V → ∃ G' ⊆ G, IsOpen G' ∧ G'.Nonempty ∧
            (c → ∃ m, ∀ x ∈ G', (x, φ x) ∈ {z | F m (e, z)}) := by
        intro c φ hφ hφF G hG hGne hGsub
        by_cases hc : c
        swap
        · exact ⟨G, Subset.rfl, hG, hGne, fun h => absurd h hc⟩
        obtain ⟨m, hm⟩ := exists_interior_of_cover (S := S) (E := fun m => {x | F m (e, (x, φ x))})
          (fun m => ((hF m).fiber e).comp (f := fun x : Point n => (x, φ x)) (Dfn.prodMk Dfn.id hφ)) hG hGne
          (fun x hx => by
            obtain ⟨m, hm⟩ := mem_iUnion.1 (hfr e (hφF x (interior_subset (hGsub hx).1).1 hc))
            exact mem_iUnion.2 ⟨m, hm⟩)
        exact ⟨G ∩ interior {x | F m (e, (x, φ x))}, inter_subset_left, hG.inter isOpen_interior, hm,
          fun _ => ⟨m, fun x hx => interior_subset (s := {x | F m (e, (x, φ x))}) hx.2⟩⟩
      obtain ⟨G₁, hG₁sub, hG₁o, hG₁ne, hG₁⟩ := shrink (a i) (fun x => f i (e, x))
        ((hfd i).comp (f := fun x : Point n => (e, x)) (by fun_prop)) (fun x => hfrf i e x) _
        (isOpen_interior.inter hVo) hG₀ Subset.rfl
      obtain ⟨G₂, hG₂sub, hG₂o, ⟨x, hx⟩, hG₂⟩ := shrink (b i) (fun x => g i (e, x))
        ((hgd i).comp (f := fun x : Point n => (e, x)) (by fun_prop)) (fun x => hfrg i e x) _
        hG₁o hG₁ne hG₁sub
      have hxE := hG₁sub (hG₂sub hx)
      obtain ⟨hd1, hd2⟩ := hdiff x hxE.2
      have hk1 : ∃ k, a i → SlopeAt (fun x => f i (e, x)) (u k) η x := by
        by_cases ha : a i
        · obtain ⟨m, hm⟩ := hG₁ ha
          obtain ⟨k, hk⟩ := slopeAt_of_lv hK hv (hLV m e) hG₂o (fun x hx => hm x (hG₂sub hx)) hx hd1 hη hu
          exact ⟨k, fun _ => hk⟩
        · exact ⟨Classical.arbitrary κ, fun h => absurd h ha⟩
      have hk2 : ∃ k, b i → SlopeAt (fun x => g i (e, x)) (u k) η x := by
        by_cases hb : b i
        · obtain ⟨m, hm⟩ := hG₂ hb
          obtain ⟨k, hk⟩ := slopeAt_of_lv hK hv (hLV m e) hG₂o hm hx hd2 hη hu
          exact ⟨k, fun _ => hk⟩
        · exact ⟨Classical.arbitrary κ, fun h => absurd h hb⟩
      obtain ⟨k₁, hk₁⟩ := hk1
      obtain ⟨k₂, hk₂⟩ := hk2
      exact (interior_subset hxE.1).2 ⟨(k₁, k₂), (interior_subset hxE.1).1, hk₁, hk₂⟩
    have hT := thin_iUnion hEdef hEthin
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨x, s⟩ hx
    have h1 : x ∈ interior (⋃ i, E i) := by
      refine interior_maximal ?_ (isOpenMap_fst _ isOpen_interior) (mem_image_of_mem Prod.fst hx)
      rintro _ ⟨⟨x', s'⟩, hx', rfl⟩
      obtain ⟨h2, h3⟩ := interior_subset hx'
      obtain ⟨i, h4, h5, h6⟩ := (hmem (e, x') s').1 h2
      refine mem_iUnion.2 ⟨i, h4, ?_⟩
      rintro ⟨k, hk⟩
      obtain ⟨l, hl⟩ := (hPB i k _).1 hk
      exact h3 ⟨⟨i, k, l⟩, hl, h5, h6⟩
    rw [hT] at h1; exact h1

/-- The shear that makes the direction `v` vertical. -/
def shear {n : ℕ} (v : Point n × ℝ) : (Point n × ℝ) ≃L[ℝ] (Point n × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z.1 - (z.2 / v.2) • v.1, z.2)
      invFun := fun z => (z.1 + (z.2 / v.2) • v.1, z.2)
      map_add' := fun z z' => by
        refine Prod.ext ?_ rfl
        show z.1 + z'.1 - ((z.2 + z'.2) / v.2) • v.1 = (z.1 - (z.2 / v.2) • v.1) + (z'.1 - (z'.2 / v.2) • v.1)
        rw [add_div]; module
      map_smul' := fun r z => by
        refine Prod.ext ?_ rfl
        show r • z.1 - ((r * z.2) / v.2) • v.1 = r • (z.1 - (z.2 / v.2) • v.1)
        rw [mul_div_assoc]; module
      left_inv := fun z => by
        refine Prod.ext ?_ rfl
        show z.1 - (z.2 / v.2) • v.1 + (z.2 / v.2) • v.1 = z.1
        abel
      right_inv := fun z => by
        refine Prod.ext ?_ rfl
        show z.1 + (z.2 / v.2) • v.1 - (z.2 / v.2) • v.1 = z.1
        abel }

theorem openCtrl_succ {n : ℕ} (hn : 1 ≤ n) (h : CtrlCover S (Point n)) : OpenCtrl S (Point n × ℝ) := by
  intro X _ U hU ho δ hδ
  obtain ⟨ι, _, W, v, hW, hthin⟩ := DirCover.succ hn (dirCover S hn) X U hU ho {v | v.2 ≠ 0}
    (isOpen_ne_fun continuous_snd continuous_const) ⟨(0, 1), one_ne_zero⟩
  -- each piece in sheared coordinates
  have hdfn : ∀ i, Dfn S (shear (v i)) ∧ Dfn S (shear (v i)).symm := fun i => by
    have h1 : (v i).2 ≠ 0 := (hW i).2.2.1
    constructor
    · show Dfn S fun z : Point n × ℝ => (z.1 - (z.2 / (v i).2) • (v i).1, z.2)
      simp only [div_eq_mul_inv]
      fun_prop
    · show Dfn S fun z : Point n × ℝ => (z.1 + (z.2 / (v i).2) • (v i).1, z.2)
      simp only [div_eq_mul_inv]
      fun_prop
  have hstep : ∀ i, ∃ (J : Type) (_ : Finite J) (Q : J → X × (Point n × ℝ) → Prop),
      (∀ j, DefP S (Q j) ∧ (∀ e, PathCtrl δ {x | Q j (e, x)}) ∧ ∀ z, Q j z → W i z) ∧
      ∀ e, interior {x | W i (e, x) ∧ ¬ ∃ j, Q j (e, x)} = ∅ := by
    intro i
    have hv : (v i).2 ≠ 0 := (hW i).2.2.1
    obtain ⟨hL, hL'⟩ := hdfn i
    have hdir := (hW i).2.2.2.1.transfer (shear (v i)) hL'
    have hLv : shear (v i) (v i) = ((0 : Point n), (v i).2) := by
      refine Prod.ext ?_ rfl
      show (v i).1 - ((v i).2 / (v i).2) • (v i).1 = 0
      rw [div_self hv, one_smul, sub_self]
    rw [hLv] at hdir
    obtain ⟨δ', hδ', hctrl⟩ := PathCtrl.preimage_equiv hδ (shear (v i)).symm
    obtain ⟨J, _, Q, hQ, hQthin⟩ := openCtrl_vertical h
      ((hW i).1.comp (f := fun z : X × (Point n × ℝ) => (z.1, (shear (v i)).symm z.2))
        (Dfn.prodMk Dfn.fst (hL'.comp Dfn.snd)))
      (fun e => ((hW i).2.1 e).preimage (shear (v i)).symm.continuous) hv hdir hδ'
    refine ⟨J, inferInstance, fun j z => Q j (z.1, shear (v i) z.2), fun j => ⟨?_, fun e => ?_, fun z hz => ?_⟩,
      fun e => ?_⟩
    · exact (hQ j).1.comp (f := fun z : X × (Point n × ℝ) => (z.1, shear (v i) z.2))
        (Dfn.prodMk Dfn.fst (hL.comp Dfn.snd))
    · have := hctrl _ ((hQ j).2.1 e)
      exact this
    · have := (hQ j).2.2 _ hz
      simpa using this
    · have h1 : {x | W i (e, x) ∧ ¬ ∃ j, Q j (e, shear (v i) x)} =
          shear (v i) ⁻¹' {x | W i (e, (shear (v i)).symm x) ∧ ¬ ∃ j, Q j (e, x)} := by
        ext x; simp
      rw [h1]
      have h3 : interior (shear (v i) ⁻¹' {x | W i (e, (shear (v i)).symm x) ∧ ¬ ∃ j, Q j (e, x)}) =
        shear (v i) ⁻¹' interior {x | W i (e, (shear (v i)).symm x) ∧ ¬ ∃ j, Q j (e, x)} :=
        ((shear (v i)).toHomeomorph.preimage_interior _).symm
      rw [h3, hQthin e, preimage_empty]
  choose J hJ Q hQ hQthin using hstep
  refine ⟨Σ i, J i, inferInstance, fun j => Q j.1 j.2, fun j => ⟨(hQ j.1 j.2).1, (hQ j.1 j.2).2.1,
    fun z hz => (hW j.1).2.2.2.2 z ((hQ j.1 j.2).2.2 z hz)⟩, fun e => ?_⟩
  -- the remainders are definable sets with empty interior in `ℝⁿ × ℝ`
  let L := splitL n
  let E : Option ι → Set (Point (n + 1)) := fun o => o.elim
    (L.symm ⁻¹' {x | U (e, x) ∧ ¬ ∃ i, W i (e, x)}) fun i => L.symm ⁻¹' {x | W i (e, x) ∧ ¬ ∃ j, Q i j (e, x)}
  have hpre : ∀ A : Set (Point n × ℝ), interior A = ∅ → interior (L.symm ⁻¹' A) = ∅ := fun A hA => by
    have h3 : interior (L.symm ⁻¹' A) = L.symm ⁻¹' interior A := (L.symm.toHomeomorph.preimage_interior A).symm
    rw [h3, hA, preimage_empty]
  have hT := thin_iUnion (S := S) (E := E) (by
      rintro (_ | i)
      · exact ((hU.and (DefP.exists_fin fun i => (hW i).1).not).fiber e).comp (dfn_splitL n).2
      · exact (((hW i).1.and (DefP.exists_fin fun j => (hQ i j).1).not).fiber e).comp (dfn_splitL n).2) (by
      rintro (_ | i)
      · exact hpre _ (hthin e)
      · exact hpre _ (hQthin i e))
  have h1 : L.symm ⁻¹' {x | U (e, x) ∧ ¬ ∃ j : Σ i, J i, Q j.1 j.2 (e, x)} ⊆ ⋃ o, E o := by
    rintro y ⟨h2, h3⟩
    by_cases h4 : ∃ i, W i (e, L.symm y)
    · obtain ⟨i, hi⟩ := h4
      exact mem_iUnion.2 ⟨some i, hi, fun ⟨j, hj⟩ => h3 ⟨⟨i, j⟩, hj⟩⟩
    · exact mem_iUnion.2 ⟨none, h2, h4⟩
  have h2 : interior (L.symm ⁻¹' {x | U (e, x) ∧ ¬ ∃ j : Σ i, J i, Q j.1 j.2 (e, x)}) = ∅ :=
    subset_empty_iff.1 ((interior_mono h1).trans hT.subset)
  have h3 : L.symm ⁻¹' interior {x | U (e, x) ∧ ¬ ∃ j : Σ i, J i, Q j.1 j.2 (e, x)} = ∅ := by
    rw [← h2]; exact L.symm.toHomeomorph.preimage_interior _
  rw [eq_empty_iff_forall_notMem] at h3 ⊢
  intro x hx
  refine h3 (L x) (?_ : L.symm (L x) ∈ interior {x | U (e, x) ∧ ¬ ∃ j : Σ i, J i, Q j.1 j.2 (e, x)})
  rw [L.symm_apply_apply]; exact hx

end LinearFlow
