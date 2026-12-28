module

public import LinearFlow.Geometry.Directed

/-!
# The directed decomposition by induction on the dimension
-/

@[expose] public section


open Set WithLp Filter Topology
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal

noncomputable section
namespace LinearFlow

variable {S : OMinimal}

/-! ### Linear changes of coordinates -/

section transfer
variable {V V' : Type} [Coord V] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Coord V'] [NormedAddCommGroup V'] [NormedSpace ℝ V']

omit [Coord V] [Coord V'] in
theorem LV.transfer {v : V} {K : ℝ} (hK : 0 ≤ K) {F : Set V} (h : LV v K F) (L : V ≃L[ℝ] V') :
    LV (L v) (‖(L : V →L[ℝ] V')‖ * K * ‖(L.symm : V' →L[ℝ] V)‖) (L.symm ⁻¹' F) := by
  intro z hz
  have h1 : Tendsto L.symm (𝓝[L.symm ⁻¹' F] z) (𝓝[F] (L.symm z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((L.symm.continuous.tendsto z).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with w hw using hw)
  filter_upwards [h1.eventually (h _ hz)] with w hw s
  have h2 : w - z = L (L.symm w - L.symm z) := by rw [map_sub, L.apply_symm_apply, L.apply_symm_apply]
  have h3 : L.symm w - L.symm z - s • v = L.symm (w - z - s • L v) := by
    rw [map_sub, map_sub, map_smul, L.symm_apply_apply]
  calc ‖w - z‖ = ‖(L : V →L[ℝ] V') (L.symm w - L.symm z)‖ := congrArg _ h2
    _ ≤ ‖(L : V →L[ℝ] V')‖ * ‖L.symm w - L.symm z‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(L : V →L[ℝ] V')‖ * (K * ‖L.symm w - L.symm z - s • v‖) :=
        mul_le_mul_of_nonneg_left (hw s) (norm_nonneg _)
    _ ≤ ‖(L : V →L[ℝ] V')‖ * (K * (‖(L.symm : V' →L[ℝ] V)‖ * ‖w - z - s • L v‖)) := by
        rw [h3]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((L.symm : V' →L[ℝ] V).le_opNorm _) hK) (norm_nonneg _)
    _ = _ := by ring

theorem Directed.transfer {X : Type*} [Coord X] {U : X × V → Prop} {v : V} (h : Directed S U v)
    (L : V ≃L[ℝ] V') (hL' : Dfn S L.symm) : Directed S (fun z : X × V' => U (z.1, L.symm z.2)) (L v) := by
  obtain ⟨ι, _, F, K, hK, hF, hfr, hLV⟩ := h
  refine ⟨ι, inferInstance, fun i z => F i (z.1, L.symm z.2), _, by positivity, fun i => ?_, fun e => ?_,
    fun i e => (hLV i e).transfer hK L⟩
  · exact (hF i).comp (f := fun z : X × V' => (z.1, L.symm z.2)) (Dfn.prodMk Dfn.fst (hL'.comp Dfn.snd))
  · have h1 : frontier {x | U (e, L.symm x)} = L.symm ⁻¹' frontier {x | U (e, x)} :=
      (L.symm.toHomeomorph.preimage_frontier {x | U (e, x)}).symm
    rw [h1]
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hfr e (show L.symm x ∈ frontier {x | U (e, x)} from hx))
    exact mem_iUnion.2 ⟨i, hi⟩

theorem DirCover.transfer (h : DirCover S V) (L : V ≃L[ℝ] V') (hL : Dfn S L) (hL' : Dfn S L.symm) :
    DirCover S V' := by
  intro X _ U hU ho Ω hΩ hne
  obtain ⟨ι, _, W, v, hW, hthin⟩ := h X (fun z => U (z.1, L z.2))
    (hU.comp (f := fun z : X × V => (z.1, L z.2)) (Dfn.prodMk Dfn.fst (hL.comp Dfn.snd)))
    (fun e => (ho e).preimage L.continuous) (L ⁻¹' Ω) (hΩ.preimage L.continuous)
    (hne.preimage L.surjective)
  refine ⟨ι, inferInstance, fun i z => W i (z.1, L.symm z.2), fun i => L (v i), fun i => ⟨?_, fun e => ?_,
    (hW i).2.2.1, (hW i).2.2.2.1.transfer L hL', fun z hz => ?_⟩, fun e => ?_⟩
  · exact (hW i).1.comp (f := fun z : X × V' => (z.1, L.symm z.2)) (Dfn.prodMk Dfn.fst (hL'.comp Dfn.snd))
  · exact ((hW i).2.1 e).preimage L.symm.continuous
  · have := (hW i).2.2.2.2 _ hz
    simpa using this
  · have h1 : {x | U (e, x) ∧ ¬ ∃ i, W i (e, L.symm x)} =
        L.symm ⁻¹' {x | U (e, L x) ∧ ¬ ∃ i, W i (e, x)} := by
      ext x; simp
    rw [h1]
    have h2 := L.symm.toHomeomorph.preimage_interior {x | U (e, L x) ∧ ¬ ∃ i, W i (e, x)}
    have h3 : interior (L.symm ⁻¹' {x | U (e, L x) ∧ ¬ ∃ i, W i (e, x)}) =
      L.symm ⁻¹' interior {x | U (e, L x) ∧ ¬ ∃ i, W i (e, x)} := h2.symm
    rw [h3, hthin e, preimage_empty]

end transfer

/-! ### Dimension one -/

theorem dirCover_real : DirCover S ℝ := by
  intro X _ U hU ho Ω hΩ hne
  obtain ⟨v, hv⟩ := hne
  refine ⟨Unit, inferInstance, fun _ => U, fun _ => v, fun _ => ⟨hU, ho, hv, ?_, fun _ h => h⟩, fun e => ?_⟩
  swap
  · have : {x | U (e, x) ∧ ¬ ∃ _ : Unit, U (e, x)} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; exact h2 ⟨(), h1⟩
    rw [this, interior_empty]
  obtain ⟨ι, _, a, b, D, f, g, hdef, hmem, -⟩ := exists_intervals hU ho
  refine ⟨ι ⊕ ι, inferInstance, fun i z => Sum.elim (fun i => z.2 = f i z.1) (fun i => z.2 = g i z.1) i,
    0, le_rfl, ?_, fun e t ht => ?_, ?_⟩
  · rintro (i | i)
    · have := (hdef i).2.1
      exact DefP.eq Dfn.snd (this.comp Dfn.fst)
    · have := (hdef i).2.2
      exact DefP.eq Dfn.snd (this.comp Dfn.fst)
  · rw [(ho e).frontier_eq] at ht
    obtain ⟨hcl, hnot⟩ := ht
    have h1 : {t | U (e, t)} ⊆ ⋃ i, {t | D i e ∧ (a i → f i e ≤ t) ∧ (b i → t ≤ g i e)} := by
      intro t ht
      obtain ⟨i, h1, h2, h3⟩ := (hmem e t).1 ht
      exact mem_iUnion.2 ⟨i, h1, fun h => (h2 h).le, fun h => (h3 h).le⟩
    have h2 : IsClosed (⋃ i, {t | D i e ∧ (a i → f i e ≤ t) ∧ (b i → t ≤ g i e)}) := by
      refine isClosed_iUnion_of_finite fun i => ?_
      have e1 : IsClosed {_t : ℝ | D i e} := isClosed_const
      have e2 : IsClosed {t : ℝ | a i → f i e ≤ t} := by
        by_cases h : a i
        · rw [show {t : ℝ | a i → f i e ≤ t} = Ici (f i e) by ext t; simp [h]]; exact isClosed_Ici
        · simp [h]
      have e3 : IsClosed {t : ℝ | b i → t ≤ g i e} := by
        by_cases h : b i
        · rw [show {t : ℝ | b i → t ≤ g i e} = Iic (g i e) by ext t; simp [h]]; exact isClosed_Iic
        · simp [h]
      exact e1.inter (e2.inter e3)
    obtain ⟨i, h3, h4, h5⟩ := mem_iUnion.1 (closure_minimal h1 h2 hcl)
    by_cases h6 : a i ∧ t = f i e
    · exact mem_iUnion.2 ⟨Sum.inl i, h6.2⟩
    by_cases h7 : b i ∧ t = g i e
    · exact mem_iUnion.2 ⟨Sum.inr i, h7.2⟩
    exact absurd ((hmem e t).2 ⟨i, h3, fun h => lt_of_le_of_ne (h4 h) fun h' => h6 ⟨h, h'.symm⟩,
      fun h => lt_of_le_of_ne (h5 h) fun h' => h7 ⟨h, h'⟩⟩) hnot
  · have key : ∀ (F : X → ℝ) (e : X), LV v 0 {t : ℝ | t = F e} := by
      intro F e z hz
      filter_upwards [self_mem_nhdsWithin] with w hw s
      rw [show w = z from (show w = F e from hw).trans (show z = F e from hz).symm, sub_self, norm_zero, zero_mul]
    rintro (i | i) e
    · exact key (f i) e
    · exact key (g i) e

/-! ### The induction step -/

theorem exists_ne_zero_in_projection {n : ℕ} (hn : 1 ≤ n) (c : Point n × ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ((Prod.fst '' Metric.ball c ρ) \ {0}).Nonempty := by
  by_cases hc : c.1 = 0
  · let u : Point n := EuclideanSpace.single ⟨0, hn⟩ (ρ / 2)
    have hu : ‖u‖ = ρ / 2 := by
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]
    refine ⟨u, ⟨(u, c.2), ?_, rfl⟩, fun h => ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff]
      constructor
      · show ‖u - c.1‖ < ρ
        rw [hc, sub_zero, hu]; linarith
      · show |c.2 - c.2| < ρ
        rwa [sub_self, abs_zero]
    · rw [mem_singleton_iff] at h
      rw [h, norm_zero] at hu; linarith
  · exact ⟨c.1, ⟨c, Metric.mem_ball_self hρ, rfl⟩, hc⟩

theorem DirCover.succ {n : ℕ} (hn : 1 ≤ n) (h : DirCover S (Point n)) : DirCover S (Point n × ℝ) := by
  classical
  intro X _ U hU ho Ω hΩ hne
  -- bands over the base
  obtain ⟨ι, _, a, b, D, f, g, hdef, hmem, -⟩ := exists_intervals (Y := X × Point n)
    (U := fun q => U (q.1.1, (q.1.2, q.2)))
    (hU.comp (f := fun q : (X × Point n) × ℝ => (q.1.1, (q.1.2, q.2))) (by fun_prop))
    (fun y => (ho y.1).preimage (Continuous.prodMk_right y.2))
  obtain ⟨κ, _, c, ρ, K, hK, hball, hclass⟩ := exists_direction_classes hΩ hne
  have hfd := fun i => (hdef i).2.1
  have hgd := fun i => (hdef i).2.2
  -- the part of the base on which the boundaries are transversal to the directions of one class
  let B : ι → κ → X × Point n → Prop := fun i k y => D i y ∧
    (a i → LipAt (fun x => f i (y.1, x)) y.2 ∧ ∀ v ∈ Metric.ball (c k) (ρ k), Tr v K (fun x => f i (y.1, x)) y.2) ∧
    (b i → LipAt (fun x => g i (y.1, x)) y.2 ∧ ∀ v ∈ Metric.ball (c k) (ρ k), Tr v K (fun x => g i (y.1, x)) y.2)
  have hB : ∀ i k, DefP S (B i k) := fun i k =>
    (hdef i).1.and (((DefP.const S _).imp ((DefP.lipAt (hfd i)).and (DefP.tr_ball (hfd i) K _ _))).and
      ((DefP.const S _).imp ((DefP.lipAt (hgd i)).and (DefP.tr_ball (hgd i) K _ _))))
  let O : ι → κ → X × Point n → Prop := fun i k y => y.2 ∈ interior {x | B i k (y.1, x)}
  have hO : ∀ i k, DefP S (O i k) := fun i k => (hB i k).fiberInterior
  have hOB : ∀ i k y, O i k y → B i k y := fun i k y hy => interior_subset hy
  let Ω' : κ → Set (Point n) := fun k => (Prod.fst '' Metric.ball (c k) (ρ k)) \ {0}
  have hΩ' : ∀ k, IsOpen (Ω' k) := fun k =>
    (isOpenMap_fst _ Metric.isOpen_ball).sdiff isClosed_singleton
  have hstep := fun i k => h X (O i k) (hO i k)
    (fun e => (isOpen_interior : IsOpen (interior {x | B i k (e, x)}))) (Ω' k) (hΩ' k)
    (exists_ne_zero_in_projection hn (c k) (hball k).1)
  choose J hJ W u hW hthin using hstep
  have hut : ∀ i k l, ∃ t : ℝ, (u i k l, t) ∈ Metric.ball (c k) (ρ k) ∧ u i k l ≠ 0 := fun i k l => by
    obtain ⟨⟨⟨x, t⟩, hz, he⟩, h0⟩ := (hW i k l).2.2.1
    exact ⟨t, by rw [← he]; exact hz, h0⟩
  choose t ht hu0 using hut
  have hWB : ∀ i k l y, W i k l y → B i k y := fun i k l y hy => hOB i k y ((hW i k l).2.2.2.2 y hy)
  refine ⟨Σ i, Σ k, J i k, inferInstance, fun j z => W j.1 j.2.1 j.2.2 (z.1, z.2.1) ∧
    (a j.1 → f j.1 (z.1, z.2.1) < z.2.2) ∧ (b j.1 → z.2.2 < g j.1 (z.1, z.2.1)),
    fun j => (u j.1 j.2.1 j.2.2, t j.1 j.2.1 j.2.2), ?_, fun e => ?_⟩
  · rintro ⟨i, k, l⟩
    have hfd' := hfd i
    have hgd' := hgd i
    have hWdef := (hW i k l).1
    have hfcont : ∀ e, a i → ∀ x ∈ {x | W i k l (e, x)}, ContinuousAt (fun x => f i (e, x)) x :=
      fun e ha x hx => ((hWB i k l _ hx).2.1 ha).1.continuousAt
    have hgcont : ∀ e, b i → ∀ x ∈ {x | W i k l (e, x)}, ContinuousAt (fun x => g i (e, x)) x :=
      fun e hb x hx => ((hWB i k l _ hx).2.2 hb).1.continuousAt
    have hfb := fun e => frontier_band ((hW i k l).2.1 e) (hfcont e) (hgcont e)
    refine ⟨?_, fun e => (hfb e).1, (hball k).2 (ht i k l), ?_, ?_⟩
    · exact (hWdef.comp (f := fun z : X × (Point n × ℝ) => (z.1, z.2.1)) (by fun_prop)).and
        (((DefP.const S _).imp (DefP.lt (by fun_prop) (by fun_prop))).and
          ((DefP.const S _).imp (DefP.lt (by fun_prop) (by fun_prop))))
    · obtain ⟨ιF, _, F, KF, hKF, hF, hfr, hLV⟩ := (hW i k l).2.2.2.1
      have hcyl : 0 ≤ KF + 1 + (KF + 1) * |t i k l| / ‖u i k l‖ := by positivity
      refine ⟨ιF ⊕ Bool, inferInstance, fun m z => Sum.elim (fun m => F m (z.1, z.2.1))
        (fun s => if s then a i ∧ W i k l (z.1, z.2.1) ∧ z.2.2 = f i (z.1, z.2.1)
          else b i ∧ W i k l (z.1, z.2.1) ∧ z.2.2 = g i (z.1, z.2.1)) m,
        max K (KF + 1 + (KF + 1) * |t i k l| / ‖u i k l‖), le_max_of_le_left hK, ?_, fun e => ?_, ?_⟩
      · rintro (m | s)
        · exact (hF m).comp (f := fun z : X × (Point n × ℝ) => (z.1, z.2.1)) (by fun_prop)
        · have h1 := hWdef.comp (f := fun z : X × (Point n × ℝ) => (z.1, z.2.1)) (by fun_prop)
          cases s
          · exact (DefP.const S _).and (h1.and (DefP.eq (by fun_prop) (by fun_prop)))
          · exact (DefP.const S _).and (h1.and (DefP.eq (by fun_prop) (by fun_prop)))
      · refine (hfb e).2.trans ?_
        rintro z (hz | hz | hz)
        · obtain ⟨m, hm⟩ := mem_iUnion.1 (hfr e hz)
          exact mem_iUnion.2 ⟨Sum.inl m, hm⟩
        · exact mem_iUnion.2 ⟨Sum.inr true, hz⟩
        · exact mem_iUnion.2 ⟨Sum.inr false, hz⟩
      · rintro (m | s) e
        · exact (lv_cylinder (hu0 i k l) (t i k l) hKF (hLV m e)).mono (le_max_right _ _) Subset.rfl
        · cases s
          · by_cases hb : b i
            · refine (lv_graph (B := {x | W i k l (e, x)}) (f := fun x => g i (e, x)) (K := K) fun x hx =>
                ((hWB i k l _ hx).2.2 hb).2 _ (ht i k l)).mono (le_max_left _ _) ?_
              rintro z ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
            · rintro z ⟨h1, -⟩; exact absurd h1 hb
          · by_cases ha : a i
            · refine (lv_graph (B := {x | W i k l (e, x)}) (f := fun x => f i (e, x)) (K := K) fun x hx =>
                ((hWB i k l _ hx).2.1 ha).2 _ (ht i k l)).mono (le_max_left _ _) ?_
              rintro z ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
            · rintro z ⟨h1, -⟩; exact absurd h1 ha
    · rintro ⟨e, x, s⟩ ⟨h1, h2, h3⟩
      exact (hmem (e, x) s).2 ⟨i, (hWB i k l _ h1).1, h2, h3⟩
  · -- the remainder lies over a set with empty interior
    let E : ι ⊕ (ι × κ) → Set (Point n) := Sum.elim (fun i => {x | D i (e, x) ∧ ¬ ∃ k, O i k (e, x)})
      (fun p => {x | O p.1 p.2 (e, x) ∧ ¬ ∃ l, W p.1 p.2 l (e, x)})
    have hEdef : ∀ j, S.DefSet (E j) := by
      rintro (i | ⟨i, k⟩)
      · exact ((hdef i).1.and (DefP.exists_fin fun k => hO i k).not).fiber e
      · exact ((hO i k).and (DefP.exists_fin fun l => (hW i k l).1).not).fiber e
    have hEthin : ∀ j, interior (E j) = ∅ := by
      rintro (i | ⟨i, k⟩)
      swap
      · exact hthin i k e
      by_contra hcon
      have hGne := ne_empty_iff_nonempty.1 hcon
      obtain ⟨V, hVo, hVd, hVs⟩ := exists_dense_smooth_fin (S := S) (ι := Bool)
        (f := fun s x => if s then f i (e, x) else g i (e, x)) (by
          intro s
          cases s
          · exact (hgd i).comp (f := fun x : Point n => (e, x)) (by fun_prop)
          · exact (hfd i).comp (f := fun x : Point n => (e, x)) (by fun_prop))
      obtain ⟨x₀, hx₀, hx₀V⟩ := hVd.inter_open_nonempty _ isOpen_interior hGne
      have hdiff : ∀ x ∈ V, DifferentiableAt ℝ (fun x => f i (e, x)) x ∧
          DifferentiableAt ℝ (fun x => g i (e, x)) x := fun x hx =>
        ⟨((hVs true).contDiffAt (hVo.mem_nhds hx)).differentiableAt one_ne_zero,
          ((hVs false).contDiffAt (hVo.mem_nhds hx)).differentiableAt one_ne_zero⟩
      have hcov : interior (E (Sum.inl i)) ∩ V ⊆ ⋃ k, {x | B i k (e, x)} := by
        rintro x ⟨hx, hxV⟩
        obtain ⟨h1, h2⟩ := hdiff x hxV
        obtain ⟨k, hk⟩ := hclass _ _ x h1 h2
        refine mem_iUnion.2 ⟨k, (interior_subset hx).1, fun _ => ⟨lipAt_of_differentiableAt h1,
          fun v hv => (hk v hv).1⟩, fun _ => ⟨lipAt_of_differentiableAt h2, fun v hv => (hk v hv).2⟩⟩
      obtain ⟨k, x, ⟨hx1, -⟩, hx2⟩ := exists_interior_of_cover (S := S) (fun k => (hB i k).fiber e)
        (isOpen_interior.inter hVo) ⟨x₀, hx₀, hx₀V⟩ hcov
      exact (interior_subset hx1).2 ⟨k, hx2⟩
    have hT := thin_iUnion hEdef hEthin
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨x, s⟩ hx
    have h1 : x ∈ interior (⋃ j, E j) := by
      refine interior_maximal ?_ (isOpenMap_fst _ isOpen_interior) (mem_image_of_mem Prod.fst hx)
      rintro _ ⟨⟨x', s'⟩, hx', rfl⟩
      obtain ⟨h2, h3⟩ := interior_subset hx'
      obtain ⟨i, h4, h5, h6⟩ := (hmem (e, x') s').1 h2
      by_cases h7 : ∃ k, O i k (e, x')
      · obtain ⟨k, hk⟩ := h7
        refine mem_iUnion.2 ⟨Sum.inr (i, k), hk, ?_⟩
        rintro ⟨l, hl⟩
        exact h3 ⟨⟨i, k, l⟩, hl, h5, h6⟩
      · exact mem_iUnion.2 ⟨Sum.inl i, h4, h7⟩
    rw [hT] at h1; exact h1

/-! ### All dimensions -/

/-- The splitting of the last coordinate. -/
def splitL (n : ℕ) : (Point n × ℝ) ≃L[ℝ] Point (n + 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => concatenate p.1 (singletonCoord p.2)
      invFun := fun z => (fstCoord n 1 z, last n 1 z 0)
      map_add' := fun p q => by
        ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
          simp [concatenate, singletonCoord, Fin.append_left, Fin.append_right]
      map_smul' := fun r p => by
        ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
          simp [concatenate, singletonCoord, Fin.append_left, Fin.append_right]
      left_inv := fun p => by
        refine Prod.ext (fstCoord_concat _ _) ?_
        show last n 1 (concatenate p.1 (singletonCoord p.2)) 0 = p.2
        rw [last_concat]; rfl
      right_inv := fun z => by
        have h : singletonCoord (last n 1 z 0) = last n 1 z := by
          ext i; rw [Fin.fin_one_eq_zero i]; rfl
        show concatenate (fstCoord n 1 z) (singletonCoord (last n 1 z 0)) = z
        rw [h, split_coords] }

theorem dfn_splitL (n : ℕ) : Dfn S (splitL n) ∧ Dfn S (splitL n).symm := by
  constructor
  · refine Dfn.point fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine (congrArg (Dfn S) (funext fun p => ?_)).mpr
        (show Dfn S fun p : Point n × ℝ => p.1 i from Dfn.coordinate Dfn.fst i)
      exact Fin.append_left _ _ i
    · refine (congrArg (Dfn S) (funext fun p => ?_)).mpr
        (show Dfn S fun p : Point n × ℝ => p.2 from Dfn.snd)
      exact Fin.append_right _ _ i
  · have h1 : PolyMap (fstCoord n 1) := first n 1
    have h2 : PolyMap (last n 1) := second n 1
    exact Dfn.prodMk h1.dfn (Dfn.coordinate h2.dfn 0)

/-- **The directed decomposition**, in every dimension `n ≥ 1`. -/
theorem dirCover (S : OMinimal) {n : ℕ} (hn : 1 ≤ n) : DirCover S (Point n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    let L : ℝ ≃L[ℝ] Point 1 := LinearEquiv.toContinuousLinearEquiv
      { toFun := singletonCoord, invFun := fun p => p 0, map_add' := fun _ _ => by ext i; simp [singletonCoord],
        map_smul' := fun _ _ => by ext i; simp [singletonCoord], left_inv := fun _ => rfl,
        right_inv := fun p => by ext i; rw [Fin.fin_one_eq_zero i]; rfl }
    refine dirCover_real.transfer L ?_ ?_
    · exact Dfn.point fun _ => Dfn.id
    · exact Dfn.coordinate Dfn.id 0
  | succ n hn ih => exact (DirCover.succ hn ih).transfer (splitL n) (dfn_splitL n).1 (dfn_splitL n).2


end LinearFlow
