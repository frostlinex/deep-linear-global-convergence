module

public import LinearFlow.Geometry.OpenPart
public import DefinableGradient.KPPatch
public import DefinableGradient.KPInduction
public import DefinableGradient.KPCoincide

/-!
# Families of lower dimension

A definable family in `ℝʲ` whose fibres have dimension at most `k < j` is covered, up to a family
with fibres of dimension at most `k - 1`, by graphs over controlled pieces of `ℝᵏ`.
-/

@[expose] public section


open Set WithLp Filter Topology
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {S : OMinimal}

/-- A bounded derivative gives a slope from a finite net. -/
theorem slopeAt_of_bound {n : ℕ} {h : Point n → ℝ} {K : ℝ} (hK : 0 ≤ K) {x : Point n}
    (hd : DifferentiableAt ℝ h x) (h1 : ∀ᶠ y in 𝓝 x, ‖h y - h x‖ ≤ K * ‖y - x‖) {κ : Type} {u : κ → Point n}
    {η : ℝ} (hη : 0 < η) (hu : ∀ v : Point n, ‖v‖ ≤ K → ∃ k, ‖v - u k‖ ≤ η / 2) : ∃ k, SlopeAt h (u k) η x := by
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

theorem norm_le_sum_coord {n : ℕ} (v : Point n) : ‖v‖ ≤ ∑ i, |v i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  have := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin n))) (f := fun i => |v i|)
    (fun _ _ => abs_nonneg _)
  simpa [sq_abs] using this

theorem norm_select_le {n k : ℕ} (i : Fin k ↪ Fin n) (v : Point n) : ‖Cover.select i v‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have h : ∑ a, ‖Cover.select i v a‖ ^ 2 = ∑ b ∈ Finset.univ.map i, ‖v b‖ ^ 2 := by
    rw [Finset.sum_map]; rfl
  rw [h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- The linear map with the rows `w c`. -/
def rowsL {k j : ℕ} (w : Fin j → Point k) : Point k →L[ℝ] Point j :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => toLp 2 fun c => ⟪w c, y⟫
      map_add' := fun y z => by ext c; simp [inner_add_right]
      map_smul' := fun r y => by ext c; simp [inner_smul_right] }

theorem rowsL_apply {k j : ℕ} (w : Fin j → Point k) (y : Point k) (c : Fin j) : rowsL w y c = ⟪w c, y⟫ := rfl

theorem norm_rowsL_le {k j : ℕ} {w : Fin j → Point k} {K : ℝ} (hK : 0 ≤ K) (hw : ∀ c, ‖w c‖ ≤ K) :
    ‖rowsL w‖ ≤ j * K := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => (norm_le_sum_coord _).trans ?_
  calc ∑ c, |rowsL w y c| ≤ ∑ _c : Fin j, K * ‖y‖ := Finset.sum_le_sum fun c _ => by
        rw [rowsL_apply]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hw c) (norm_nonneg _))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- A finite convex subset of the line has at most one element. -/
theorem subsingleton_of_finite_convex {C : Set ℝ} (hC : Convex ℝ C) (hf : C.Finite) : C.Subsingleton := by
  intro a ha b hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (Icc_infinite h) (hf.subset (hC.ordConnected.out ha hb))
  · exact (Icc_infinite h) (hf.subset (hC.ordConnected.out hb ha))

/-- The set of values of the coordinate `c` on the fibre of the projection `i` over `u`. -/
def coordFib {X : Type} {j k : ℕ} (A : X × Point j → Prop) (i : Fin k ↪ Fin j) (c : Fin j)
    (z : (X × Point k) × ℝ) : Prop :=
  ∃ x : Point j, A (z.1.1, x) ∧ Cover.select i x = z.1.2 ∧ x c = z.2

theorem dfn_select {j k : ℕ} (i : Fin k ↪ Fin j) : Dfn S (Cover.select i : Point j → Point k) :=
  Dfn.point fun a => Dfn.coordinate Dfn.id (i a)

theorem defP_coordFib {X : Type} [Coord X] {j k : ℕ} {A : X × Point j → Prop} (hA : DefP S A)
    (i : Fin k ↪ Fin j) (c : Fin j) : DefP S (coordFib A i c) := by
  refine DefP.exists (P := fun (z : (X × Point k) × ℝ) (x : Point j) =>
    A (z.1.1, x) ∧ Cover.select i x = z.1.2 ∧ x c = z.2) ?_
  refine (hA.comp (f := fun q : ((X × Point k) × ℝ) × Point j => (q.1.1.1, q.2)) (by fun_prop)).and
    ((DefP.eq ((dfn_select i).comp Dfn.snd) (by fun_prop)).and (DefP.eq (by fun_prop) (by fun_prop)))

/-- Over a generic point the fibres of a projection to `ℝᵏ` are finite. -/
theorem exists_exceptional {j k : ℕ} {E : Set (Point j)} (hE : S.DefSet E) (hdim : dimension E ≤ (k : EReal))
    (i : Fin k ↪ Fin j) (c : Fin j) :
    ∃ B : Set (Point k), S.DefSet B ∧ interior B = ∅ ∧
      ∀ u ∉ B, {t : ℝ | ∃ x ∈ E, Cover.select i x = u ∧ x c = t}.Finite := by
  by_cases hc : c ∈ range i
  · obtain ⟨a, rfl⟩ := hc
    have hempty : S.DefSet (∅ : Set (Point k)) := (DefP.const (X := Point k) S False).congr
      (Q := fun x => x ∈ (∅ : Set (Point k))) fun x => by simp
    refine ⟨∅, hempty, interior_empty, fun u _ => (finite_singleton (u a)).subset ?_⟩
    rintro t ⟨x, -, rfl, rfl⟩
    exact mem_singleton_iff.2 rfl
  let j' : Fin (k + 1) ↪ Fin j := ⟨_, Fin.snoc_injective_of_injective i.injective hc⟩
  have hdef : S.DefSet (Cover.select j' '' E) := Boundary.coord_def S hE j'
  have hthin : interior (Cover.select j' '' E) = ∅ := by
    by_contra h
    have h1 : ((k + 1 : ℕ) : EReal) ≤ dimension E := le_sSup ⟨k + 1, j', rfl, ne_empty_iff_nonempty.1 h⟩
    have h2 : k + 1 ≤ k := by exact_mod_cast h1.trans hdim
    omega
  obtain ⟨B, hB, hB0, hfin⟩ := Cover.vertical_exceptional hdef hthin
  refine ⟨B, hB, hB0, fun u hu => (hfin u hu).subset ?_⟩
  rintro t ⟨x, hx, hxu, hxt⟩
  refine ⟨x, hx, ?_⟩
  ext a
  refine Fin.lastCases ?_ (fun a => ?_) a
  · show x (j' (Fin.last k)) = concatenate u (singletonCoord t) (Fin.last k)
    have h1 : j' (Fin.last k) = c := Fin.snoc_last (α := fun _ => Fin j) _ _
    have h2 : concatenate u (singletonCoord t) (Fin.last k) = t := Fin.append_right _ _ (0 : Fin 1)
    rw [h1, hxt, h2]
  · show x (j' (Fin.castSucc a)) = concatenate u (singletonCoord t) (Fin.castSucc a)
    have h1 : j' (Fin.castSucc a) = i a := Fin.snoc_castSucc (α := fun _ => Fin j) _ _ _
    have h2 : concatenate u (singletonCoord t) (Fin.castSucc a) = u a := Fin.append_left _ _ a
    rw [h1, h2, ← hxu]; rfl

/-- **One step.** Up to a family without `k`-dimensional patches in its fibres, a family with fibres of
dimension at most `k` is a finite union of families with controlled fibres. -/
theorem lower_step {j k : ℕ} (hkj : k ≤ j) (h : CtrlCover S (Point k)) {X : Type} [Coord X]
    {A : X × Point j → Prop} (hA : DefP S A) (hdim : ∀ e, dimension {x | A (e, x)} ≤ (k : EReal)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Finite ι) (Q : ι → X × Point j → Prop),
      (∀ i, DefP S (Q i) ∧ (∀ e, PathCtrl δ {x | Q i (e, x)}) ∧ ∀ z, Q i z → A z) ∧
      ∀ e, ¬ Cover.Patch {x | A (e, x) ∧ ¬ ∃ i, Q i (e, x)} k := by
  classical
  obtain ⟨K, hK, hpatch⟩ := KP.patch_bound hkj
  -- sheets over the coordinate planes
  choose N C hC hconv hCU using fun (i : Fin k ↪ Fin j) (c : Fin j) =>
    exists_convex_cover_def (defP_coordFib hA i c)
  choose f hf hfC using fun (i : Fin k ↪ Fin j) (c : Fin j) (r : Fin (N i c)) =>
    exists_dfn_choice (P := fun (y : X × Point k) (t : ℝ) => C i c r (y, t)) (hC i c r)
  let Sh : (Fin k ↪ Fin j) → Type := fun i => (c : Fin j) → Fin (N i c)
  let g : (i : Fin k ↪ Fin j) → Sh i → X × Point k → Point j := fun i σ y =>
    toLp 2 fun c => f i c (σ c) y
  have hg : ∀ i σ, Dfn S (g i σ) := fun i σ => Dfn.point fun c => hf i c (σ c)
  -- the parameters
  let M : ℝ := (j : ℝ) + 1
  have hM : 0 < M := by positivity
  let η : ℝ := δ / (8 * M)
  have hη : 0 < η := by positivity
  let δ₁ : ℝ := min 1 (δ / (4 * M * K))
  have hδ₁ : 0 < δ₁ := by positivity
  obtain ⟨κ, _, _, u, huK, hu⟩ := exists_net k K hK.le (half_pos hη)
  -- the bases
  let B : (i : Fin k ↪ Fin j) → Sh i → (Fin j → κ) → X × Point k → Prop := fun i σ m y =>
    A (y.1, g i σ y) ∧ Cover.select i (g i σ y) = y.2 ∧
      ∀ c, SlopeAt (fun v => f i c (σ c) (y.1, v)) (u (m c)) η y.2
  have hB : ∀ i σ m, DefP S (B i σ m) := fun i σ m =>
    (hA.comp (f := fun y : X × Point k => (y.1, g i σ y)) (Dfn.prodMk Dfn.fst (hg i σ))).and
      ((DefP.eq ((dfn_select i).comp (hg i σ)) Dfn.snd).and
        (DefP.forall_fin fun c => DefP.slopeAt (hf i c (σ c)) _ _))
  choose J hJ P hP hPB using fun i σ m => h X (B i σ m) (hB i σ m) δ₁ hδ₁
  refine ⟨Σ i, Σ σ : Sh i, Σ m, J i σ m, inferInstance, fun q z =>
    P q.1 q.2.1 q.2.2.1 q.2.2.2 (z.1, Cover.select q.1 z.2) ∧ z.2 = g q.1 q.2.1 (z.1, Cover.select q.1 z.2),
    ?_, fun e hpat => ?_⟩
  · rintro ⟨i, σ, m, l⟩
    have hPB' : ∀ y, P i σ m l y → B i σ m y := fun y hy => (hPB i σ m y).2 ⟨l, hy⟩
    have hsel : Dfn S fun z : X × Point j => (z.1, Cover.select i z.2) :=
      Dfn.prodMk Dfn.fst ((dfn_select i).comp Dfn.snd)
    refine ⟨((hP i σ m l).1.comp hsel).and (DefP.eq Dfn.snd ((hg i σ).comp hsel)), fun e => ?_, ?_⟩
    · -- the fibre is a graph over a controlled set
      let E : Set (Point k) := {v | P i σ m l (e, v)}
      have himg : {x | P i σ m l (e, Cover.select i x) ∧ x = g i σ (e, Cover.select i x)} =
          (fun v => g i σ (e, v)) '' E := by
        ext x; constructor
        · rintro ⟨h1, h2⟩; exact ⟨_, h1, h2.symm⟩
        · rintro ⟨v, hv, rfl⟩
          have h1 : Cover.select i (g i σ (e, v)) = v := (hPB' _ hv).2.1
          show P i σ m l (e, Cover.select i (g i σ (e, v))) ∧
            g i σ (e, v) = g i σ (e, Cover.select i (g i σ (e, v)))
          rw [h1]; exact ⟨hv, rfl⟩
      show PathCtrl δ {x | P i σ m l (e, Cover.select i x) ∧ x = g i σ (e, Cover.select i x)}
      rw [himg]
      refine (PathCtrl.graph (η := j * η) (L := rowsL fun c => u (m c)) hδ₁.le (by positivity)
        ((hP i σ m l).2 e) (fun x hx => ?_) (fun x hx y hy => ?_)).mono ?_
      · have h1 := eventually_all.2 fun c => (hPB' _ hx).2.2 c
        filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with y hy
        refine (norm_le_sum_coord _).trans ?_
        calc ∑ c, |(g i σ (e, y) - g i σ (e, x) - rowsL (fun c => u (m c)) (y - x)) c|
            ≤ ∑ _c : Fin j, η * ‖y - x‖ := Finset.sum_le_sum fun c _ => hy c
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      · have h1 : Cover.select i (g i σ (e, x)) = x := (hPB' _ hx).2.1
        have h2 : Cover.select i (g i σ (e, y)) = y := (hPB' _ hy).2.1
        calc ‖y - x‖ = ‖Cover.select i (g i σ (e, y) - g i σ (e, x))‖ := by rw [map_sub, h1, h2]
          _ ≤ _ := norm_select_le i _
      · have h1 := norm_rowsL_le hK.le fun c => huK (m c)
        have hδ₁1 : δ₁ ≤ 1 := min_le_left _ _
        have h2 : M * K * δ₁ ≤ δ / 4 := by
          calc M * K * δ₁ ≤ M * K * (δ / (4 * M * K)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            _ = δ / 4 := by field_simp
        have h3 : M * η = δ / 8 := by simp only [η]; field_simp
        have hj : (j : ℝ) ≤ M := by simp only [M]; linarith
        have h4 : ‖rowsL fun c => u (m c)‖ * δ₁ ≤ δ / 4 := by
          refine le_trans ?_ h2
          refine mul_le_mul_of_nonneg_right (h1.trans ?_) hδ₁.le
          exact mul_le_mul_of_nonneg_right hj hK.le
        have h5 : j * η * (1 + δ₁) ≤ δ / 4 := by
          have h6 : j * η ≤ δ / 8 := (mul_le_mul_of_nonneg_right hj hη.le).trans h3.le
          have h7 : 0 ≤ j * η := by positivity
          nlinarith
        linarith
    · rintro ⟨e, x⟩ ⟨h1, h2⟩
      have := (hPB' _ h1).1
      have h3 : g i σ (e, Cover.select i x) = x := h2.symm
      simpa only [h3] using this
  · -- a patch of the remainder would be met by one of the pieces
    obtain ⟨i, U, g₀, hUne, hUo, hmaps, hsec, hlip⟩ := hpatch _ hpat
    have hAe : S.DefSet {x | A (e, x)} := hA.fiber e
    choose Bx hBx hBx0 hBxf using fun c => exists_exceptional hAe (hdim e) i c
    have hBthin := thin_iUnion hBx hBx0
    obtain ⟨V, hVo, hVd, hVs⟩ := exists_dense_smooth_fin (S := S) (ι := Σ c, Fin (N i c))
      (f := fun q v => f i q.1 q.2 (e, v)) fun q =>
        (hf i q.1 q.2).comp (f := fun v : Point k => (e, v)) (by fun_prop)
    have hBdef : S.DefSet (⋃ c, Bx c) :=
      (DefP.exists_fin (P := fun c (v : Point k) => v ∈ Bx c) fun c => hBx c).congr
        (Q := fun v => v ∈ ⋃ c, Bx c) fun v => by simp
    have hd1 : Dense (closure (⋃ c, Bx c))ᶜ :=
      interior_eq_empty_iff_dense_compl.1 (interior_closure_eq_empty hBdef hBthin)
    have hd2 : Dense (V ∩ (closure (⋃ c, Bx c))ᶜ) := hVd.inter_of_isOpen_left hd1 hVo
    have hU' : (U ∩ (V ∩ (closure (⋃ c, Bx c))ᶜ)).Nonempty := hd2.inter_open_nonempty U hUo hUne
    have hU'o : IsOpen (U ∩ (V ∩ (closure (⋃ c, Bx c))ᶜ)) :=
      hUo.inter (hVo.inter isClosed_closure.isOpen_compl)
    -- on an open set the section is one of the sheets
    have hgcont : ContinuousOn g₀ U := by
      have : LipschitzOnWith (Real.toNNReal K) g₀ U := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK.le]; exact hlip x hx y hy
      exact this.continuousOn
    obtain ⟨φ, D, ⟨σ, rfl⟩, hDsub, hDo, ⟨x, hx⟩, hφ⟩ := KP.coincide
      (T := range fun σ : Sh i => fun (c : Fin j) (v : Point k) => f i c (σ c) (e, v)) (finite_range _) hU'o hU'
      (hgcont.mono inter_subset_left) (by
        rintro _ ⟨σ, rfl⟩ c
        exact (hVs ⟨c, σ c⟩).continuousOn.mono fun v hv => hv.2.1) (fun v hv => by
        -- the value of the section is a combination of sheets
        have h1 : ∀ c, ∃ r, f i c r (e, v) = g₀ v c := by
          intro c
          have h2 : v ∉ Bx c := fun h => hv.2.2 (subset_closure (mem_iUnion.2 ⟨c, h⟩))
          have h3 : coordFib A i c ((e, v), g₀ v c) := ⟨g₀ v, (hmaps hv.1).1, hsec v hv.1, rfl⟩
          obtain ⟨r, hr⟩ := (hCU i c _).1 h3
          refine ⟨r, ?_⟩
          have h4 : {t | C i c r ((e, v), t)}.Finite :=
            (hBxf c v h2).subset fun t ht => (hCU i c ((e, v), t)).2 ⟨r, ht⟩
          exact subsingleton_of_finite_convex (hconv i c r (e, v)) h4 (hfC i c r (e, v) ⟨_, hr⟩) hr
        choose r hr using h1
        exact ⟨_, ⟨r, rfl⟩, fun c => hr c⟩)
    have hxU := hDsub hx
    have hgx : g i σ (e, x) = g₀ x := by ext c; exact hφ x hx c
    -- the slopes of the sheets
    have hsl : ∀ c, ∃ q, SlopeAt (fun v => f i c (σ c) (e, v)) (u q) η x := by
      intro c
      refine slopeAt_of_bound hK.le (((hVs ⟨c, σ c⟩).contDiffAt (hVo.mem_nhds hxU.2.1)).differentiableAt
        one_ne_zero) ?_ hη hu
      filter_upwards [hDo.mem_nhds hx] with y hy
      rw [show f i c (σ c) (e, y) = g₀ y c from hφ y hy c, show f i c (σ c) (e, x) = g₀ x c from hφ x hx c]
      exact (PiLp.norm_apply_le (g₀ y - g₀ x) c).trans (hlip y (hDsub hy).1 x hxU.1)
    choose q hq using hsl
    have hBx' : B i σ q (e, x) := by
      refine ⟨?_, ?_, hq⟩
      · show A (e, g i σ (e, x))
        rw [hgx]; exact (hmaps hxU.1).1
      · show Cover.select i (g i σ (e, x)) = x
        rw [hgx]; exact hsec x hxU.1
    obtain ⟨l, hl⟩ := (hPB i σ q _).1 hBx'
    refine (hmaps hxU.1).2 ⟨⟨i, σ, q, l⟩, ?_, ?_⟩
    · show P i σ q l (e, Cover.select i (g₀ x))
      rw [hsec x hxU.1]; exact hl
    · show g₀ x = g i σ (e, Cover.select i (g₀ x))
      rw [hsec x hxU.1, hgx]

end LinearFlow
