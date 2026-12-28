module

public import LinearFlow.Assembly.ExistsCode
public import LinearFlow.Assembly.Cov

/-!
# Items (8)-(10) and the dimension bound (6.1) for fixed accuracy
-/

@[expose] public section


open Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {n ℓ k k₀ N : ℕ} {S : OMinimal} {F : Point n → ℝ} {O : Set (Point n)} {𝓗 : Set (LocalFun O)}
  {γ ρ : ℝ}

/-- The exponent `β = 1/(N+1)`. -/
def βOf (N : ℕ) : ℝ := ((N + 1 : ℕ) : ℝ)⁻¹

theorem βOf_pos (N : ℕ) : 0 < βOf N := by unfold βOf; positivity

/-- The class determined by the frozen items, a piece, a box with its center, rational slopes and
an entry time. -/
def Frozen.cls (z : Frozen n ℓ O) (N : ℕ) (γ ρ : ℝ) (Q : Env n × Point n → Prop) (b : Fin n → ℚ × ℚ)
    (ι : Fin n → ℝ) (ϑ : ℝ) (χ : Fin n → ℚ) (s₀ : ℕ) : ClassData n ℓ where
  D := z.D γ
  B := z.ball
  h := fun y => toLp 2 fun i => (z.H i).toFun y
  h' := fun y => toPointL fun i => fderiv ℝ (z.H i).toFun y
  Ξ := z.Ξ
  Q := Q
  box := b
  ι := ι
  χ := fun i => (χ i : ℝ)
  β := βOf N
  γ := γ
  ρ := ρ
  g := z.g
  ε := z.ε γ
  κ := z.κ
  ν := z.ν
  δh := δhOf n z.ν
  ϑ := ϑ
  ω := ωOf n ρ ϑ
  s₀ := s₀

theorem hasFDerivAt_endpoint (z : Frozen n ℓ O) (hz : z.Static k k₀) {y : Point n} (hy : y ∈ z.ball) :
    HasFDerivAt (fun y => (toLp 2 fun i => (z.H i).toFun y : Point ℓ))
      (toPointL fun i => fderiv ℝ (z.H i).toFun y) y := by
  have h1 : HasFDerivAt (fun y i => (z.H i).toFun y)
      (ContinuousLinearMap.pi fun i => fderiv ℝ (z.H i).toFun y) y := by
    refine hasFDerivAt_pi.2 fun i => ?_
    have h2 := hz.ball_dom i (Metric.ball_subset_closedBall hy)
    exact (((z.H i).contDiffOn.differentiableOn one_ne_zero).differentiableAt
      ((z.H i).isOpen_dom.mem_nhds h2)).hasFDerivAt
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ℓ => ℝ)).symm.toContinuousLinearMap.hasFDerivAt).comp y h1

/-- The relations of Section 5.1 hold for the class. -/
theorem Frozen.valid (hn : 0 < n) (hF : AnalyticOnNhd ℝ F O) {z : Frozen n ℓ O} (hz : z.Static k k₀)
    (hγ : 0 < γ) (hγβ : γ < βOf N) (hρ : 0 < ρ) {Q : Env n × Point n → Prop}
    (hQ : ∀ e x₀ x₁, Q (e, x₀) → Q (e, x₁) → PairEst (z.D γ) (z.ε γ) (x₁ - x₀)
      (yval F (z.D γ) e x₁ - yval F (z.D γ) e x₀) (wval F (z.D γ) e x₁ - wval F (z.D γ) e x₀))
    {b : Fin n → ℚ × ℚ} (hb : GoodBox b) {ι : Fin n → ℝ} {ϑ : ℝ} (hϑ : 0 < ϑ) (hι : ∀ i, 0 < ι i)
    (hbox : ∀ τ : Fin n → ℝ, (∀ i, |τ i| ≤ ϑ) → InBox b fun i => ι i * Real.exp (τ i))
    {χ : Fin n → ℚ} (hχ : ∀ i, (χ i : ℝ) ∈ Icc (0:ℝ) 1) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    (z.cls N γ ρ Q b ι ϑ χ s₀).Valid F O := by
  have hν := hz.ν_pos
  have hg := hz.g_pos
  have hκ : 0 < z.κ := κOf_pos hν (norm_nonneg _)
  have hε : 0 < z.ε γ := εOf_pos hγ hg hκ
  have hsub : z.ball ⊆ Metric.closedBall z.y₀ z.r₀ := Metric.ball_subset_closedBall
  have hcl : closure z.ball ⊆ Metric.closedBall z.y₀ z.r₀ := closure_minimal hsub Metric.isClosed_closedBall
  exact
    { n_pos := hn
      analytic := hF
      convex := convex_ball _ _
      compact := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl
      subset := hcl.trans hz.ball_sub
      frame := hz.orth
      blk_le := hz.blk_le
      m_le := hz.m_le
      η_nonneg := (ηOf_pos hε hν (norm_nonneg _)).le
      Bd_one := BdOf_one
      Bd_large := BdOf_spec hε
      g_pos := hg
      κ_pos := hκ
      κ_le := κOf_le
      ε_pos := hε
      ν_pos := hν
      δh_nonneg := (δhOf_pos hν).le
      gap := hz.gap
      inv := hz.inv
      ε_lt := εOf_lt hγ
      ε_le := εOf_le
      δh_le := δhOf_spec.le
      κ_Ξ := κOf_spec hν (norm_nonneg _)
      η_Ξ := ηOf_spec hν (norm_nonneg _)
      sing := hz.dual.sing hν
      γ_pos := hγ
      γ_lt := hγβ
      ω_pos := ωOf_pos hρ hϑ
      ω_le := ωOf_le
      ϑ_pos := hϑ
      rate := ωOf_spec hρ hϑ
      χ_mem := hχ
      box_good := hb
      ι_pos := hι
      box_center := hbox
      endpoint := fun y hy => ⟨hasFDerivAt_endpoint z hz hy, hz.endpoint y hy⟩
      piece := hQ
      s₀_ge := by show (1:ℝ) ≤ (s₀ : ℝ); exact_mod_cast hs₀ }

/-- A rational number in `[0,1]` close to a given number in `[0,1]`. -/
theorem exists_rat_unit {χ ω : ℝ} (hχ : χ ∈ Icc (0:ℝ) 1) (hω : 0 < ω) :
    ∃ q : ℚ, (q:ℝ) ∈ Icc (0:ℝ) 1 ∧ |(q:ℝ) - χ| < ω := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show max 0 (χ - ω) < min 1 (χ + ω) by
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨one_pos, by linarith [hχ.2]⟩, ⟨by linarith [hχ.1], by linarith⟩⟩)
  rw [max_lt_iff] at h1
  rw [lt_min_iff] at h2
  exact ⟨q, ⟨h1.1.le, h2.1.le⟩, by rw [abs_lt]; constructor <;> linarith [h1.2, h2.2]⟩

/-- **Items (9) and (10).** After the piece and the box, every solution has rational slopes and
an entry time that put it into one class, and it stays in one compact set of the exhaustion
before the entry time. -/
theorem exists_entry {z : Frozen n ℓ O} {x : ℝ → Point n}
    (hx : z.Dyn γ S F N x) {Q : Env n × Point n → Prop} {b : Fin n → ℚ × ℚ} {ι : Fin n → ℝ} {ϑ : ℝ}
    (hω : 0 < ωOf n ρ ϑ)
    (hpiece : ∀ᶠ s in atTop, ∀ v, InBox b v → Q ((z.D γ).env F (state x s) v, logTime x s))
    {K : ℕ → Set (Point n)} (hK : ∀ C, IsCompact C → C ⊆ O → ∃ j, C ⊆ K j) :
    ∃ (χ : Fin n → ℚ) (s₀ j : ℕ), (∀ i, (χ i : ℝ) ∈ Icc (0:ℝ) 1) ∧ 1 ≤ s₀ ∧
      (z.cls N γ ρ Q b ι ϑ χ s₀).Mem F O x ∧ ∀ t ∈ Icc 0 (Real.exp s₀ - 1), x t ∈ K j := by
  classical
  obtain ⟨xs, hxsB, hlim, hh0, hter⟩ := hx.limit
  -- slopes
  have hsl : ∀ i : Fin n, ∃ q : ℚ, (q:ℝ) ∈ Icc (0:ℝ) 1 ∧ ∀ᶠ s in atTop,
      1 ≤ (z.D γ).scN F (state x s) i ∧ ∃ d : ℝ, |d| ≤ ωOf n ρ ϑ ∧
        HasDerivAt (fun s => Real.log ((z.D γ).scN F (state x s) i) - q * s) d s := by
    intro i
    by_cases him : (i : ℕ) < z.m
    · obtain ⟨χs, hχs, hlimχ⟩ := hx.slope i him.le
      obtain ⟨q, hq, hqχ⟩ := exists_rat_unit hχs (show 0 < ωOf n ρ ϑ / 2 by positivity)
      have hsc : (fun s => (z.D γ).scN F (state x s) i) = fun s => scaleOf F z.c i (state x s) := by
        funext s
        show (if (i : ℕ) < z.m then scaleOf F z.c i (state x s) else 1) = _
        rw [ite_eq_left him]
      have hge : ∀ᶠ s in atTop, 1 ≤ scaleOf F z.c i (state x s) := by
        by_cases h0 : (i : ℕ) = 0
        · exact Eventually.of_forall fun s => by rw [h0, scaleOf_zero]
        · exact (hx.inf i him.le h0).eventually_ge_atTop 1
      refine ⟨q, hq, ?_⟩
      have h1 : ∀ᶠ s in atTop, |deriv (fun s => scaleOf F z.c i (state x s)) s /
          scaleOf F z.c i (state x s) - χs| < ωOf n ρ ϑ / 2 := by
        have := (hlimχ.sub_const χs).abs
        rw [sub_self, abs_zero] at this
        exact this.eventually_lt_const (by positivity)
      filter_upwards [hge, h1, hx.smooth i him.le] with s h2 h3 h4
      rw [show (z.D γ).scN F (state x s) i = scaleOf F z.c i (state x s) from congrFun hsc s]
      refine ⟨h2, deriv (fun s => scaleOf F z.c i (state x s)) s / scaleOf F z.c i (state x s) - q, ?_, ?_⟩
      · rw [abs_lt] at h3 hqχ
        rw [abs_le]
        constructor <;> linarith
      · have h5 : HasDerivAt (fun s => Real.log (scaleOf F z.c i (state x s)))
            (deriv (fun s => scaleOf F z.c i (state x s)) s / scaleOf F z.c i (state x s)) s :=
          h4.hasDerivAt.log (by linarith)
        have h6 := (h5.fun_sub ((hasDerivAt_id' s).const_mul (q:ℝ))).congr_deriv
          (show _ - (q:ℝ) * 1 = _ - (q:ℝ) by rw [mul_one])
        have h7 : (fun s => Real.log ((z.D γ).scN F (state x s) i) - q * s) =
            fun s => Real.log (scaleOf F z.c i (state x s)) - q * s := by
          funext r; rw [show (z.D γ).scN F (state x r) i = scaleOf F z.c i (state x r) from congrFun hsc r]
        rw [h7]; exact h6
    · refine ⟨0, by simp, Eventually.of_forall fun s => ?_⟩
      have hsc : ∀ s, (z.D γ).scN F (state x s) i = 1 := fun s => by
        show (if (i : ℕ) < z.m then scaleOf F z.c i (state x s) else 1) = 1
        rw [ite_eq_right him]
      refine ⟨(hsc s).ge, 0, by simpa using hω.le, ?_⟩
      have : (fun s => Real.log ((z.D γ).scN F (state x s) i) - ((0:ℚ):ℝ) * s) = fun _ => 0 := by
        funext r; rw [hsc r]; simp
      rw [this]; exact hasDerivAt_const s 0
  choose χ hχ hslope using hsl
  -- a common entry time
  have hxB : ∀ᶠ s in atTop, logTime x s ∈ z.ball :=
    (tendsto_logTime hlim).eventually (Metric.isOpen_ball.mem_nhds hxsB)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (((eventually_all.2 hslope).and hter).and (hxB.and hpiece))
  obtain ⟨s₁, hs₁⟩ := exists_nat_ge T
  let s₀ : ℕ := max s₁ 1
  have hs₀T : ∀ s : ℝ, (s₀ : ℝ) ≤ s → T ≤ s := fun s hs => by
    have : (s₁ : ℝ) ≤ s₀ := by exact_mod_cast le_max_left s₁ 1
    linarith
  -- the compact set
  have hcomp : IsCompact (x '' Icc 0 (Real.exp s₀ - 1)) :=
    isCompact_Icc.image_of_continuousOn (hx.flow.continuousOn.mono fun t ht => ht.1)
  obtain ⟨j, hj⟩ := hK _ hcomp (by rintro _ ⟨t, ht, rfl⟩; exact hx.flow.mem t ht.1)
  refine ⟨χ, s₀, j, hχ, le_max_right _ _, ?_, fun t ht => hj (mem_image_of_mem _ ht)⟩
  exact
    { flow := hx.flow
      limit := ⟨xs, hxsB, by
        ext i; exact hh0 i, fun s hs => (hT s (hs₀T s hs)).1.2⟩
      ball := fun s hs => (hT s (hs₀T s hs)).2.1
      scale_ge := fun s hs i => ((hT s (hs₀T s hs)).1.1 i).1
      slope := fun i s hs s' hs' => by
        choose! d hd1 hd2 using fun s (hs : (s₀:ℝ) ≤ s) => ((hT s (hs₀T s hs)).1.1 i).2
        have := (convex_Ici (s₀:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun s => Real.log ((z.D γ).scN F (state x s) i) - χ i * s) (f' := d) (C := ωOf n ρ ϑ)
          (fun r hr => (hd2 r hr).hasDerivWithinAt) (fun r hr => hd1 r hr) hs' hs
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
        exact this
      piece := fun s hs => (hT s (hs₀T s hs)).2.2 }

/-- **The bound (6.1) for fixed frozen items.** -/
theorem cov_frozen (hn : 0 < n) (hF : AnalyticOnNhd ℝ F O) (hO : IsOpen O) (hS : ControlledPaths S)
    (hdef : DefinableOnBalls S F O) {z : Frozen n ℓ O} (hz : z.Static k k₀) (hγ : 0 < γ)
    (hγβ : γ < βOf N) (hρ : 0 < ρ) :
    Cov (fun x => z.Dyn γ S F N x) (ENNReal.ofReal
      ((ρ + (βOf N - γ) * (n - k - k₀ : ℕ) + βOf N * (k₀ - ℓ : ℕ)) / (βOf N - γ))) := by
  classical
  have hν := hz.ν_pos
  have hg := hz.g_pos
  have hκ : 0 < z.κ := κOf_pos hν (norm_nonneg _)
  have hε : 0 < z.ε γ := εOf_pos hγ hg hκ
  have hsub : z.ball ⊆ O := Metric.ball_subset_closedBall.trans hz.ball_sub
  have hFB : AnalyticOnNhd ℝ F z.ball := hF.mono hsub
  have hFd : S.DefScalar z.ball F := hdef _ _ hz.ball_sub
  -- (8) the partition, fixed once and for all
  obtain ⟨K, Q, hQ, hQG, hQp⟩ := exists_pair_pieces (D := z.D γ) hn Metric.isOpen_ball hFB hFd hS hz.orth
    (δ := z.δ γ) (g := z.g) (ε := z.ε γ) (ηOf_pos hε hν (norm_nonneg _)).le ηOf_le (δOf_pos hg hε) δOf_le hg
    hz.bdd (small_spec hg hε hν (norm_nonneg _))
  obtain ⟨E, hE, hEex⟩ := exists_compact_exhaustion hO
  refine Cov.mono (P' := fun x => ∃ (b : Fin n → ℚ × ℚ) (q : Fin K), GoodBox b ∧ z.Dyn γ S F N x ∧
    ∀ᶠ s in atTop, ∀ v, InBox b v → Q q ((z.D γ).env F (state x s) v, logTime x s)) ?_ fun x hx => ?_
  swap
  · -- the piece and the box of a solution
    obtain ⟨xs, hxsB, hlim, -, -⟩ := hx.limit
    have hxB : ∀ᶠ s in atTop, logTime x s ∈ z.ball :=
      (tendsto_logTime hlim).eventually (Metric.isOpen_ball.mem_nhds hxsB)
    have hbd : ∀ᶠ s in atTop, ∀ i ∈ Finset.range (z.m + 1), i ≠ 0 →
        (z.D γ).Bd ≤ scaleOf F z.c i (state x s) := by
      refine (Finset.eventually_all _).2 fun i hi => ?_
      by_cases h0 : i = 0
      · exact Eventually.of_forall fun s h => absurd h0 h
      · filter_upwards [(hx.inf i (by simp at hi; omega) h0).eventually_ge_atTop (z.D γ).Bd] with s hs _ using hs
    have hcov : ∀ᶠ s in atTop, ∀ v : Fin n → ℝ, (∀ i, v i ∈ Ioo (1:ℝ) 2) →
        ∃ q, Q q ((z.D γ).env F (state x s) v, logTime x s) := by
      filter_upwards [hx.diff, hxB, hbd] with s h1 h2 h3 v hv
      refine (hQG _).1 ⟨h2, ?_, fun i hi1 him => h3 i (Finset.mem_range.2 (Nat.lt_succ_of_le him)) (by omega), fun ξ => ?_⟩
      · exact admissible_env (D := z.D γ) (F := F) hz.m_le (state x s) fun i => ⟨(hv i).1.le, (hv i).2.le⟩
      · exact h1 _ (admissible_env (D := z.D γ) (F := F) hz.m_le (state x s)
          fun i => ⟨(hv i).1.le, (hv i).2.le⟩) ξ
    obtain ⟨b, q, hb, hpiece⟩ := exists_piece_box hn Metric.isOpen_ball hFB hFd hx.tame hxB hQ hcov
    exact ⟨b, q, hb, hx, hpiece⟩
  refine Cov.exists fun b => Cov.exists fun q => ?_
  by_cases hb : GoodBox b
  swap
  · exact Cov.of_false fun x hx => hb hx.1
  -- (9) the slopes and (10) the entry time
  obtain ⟨ι, ϑ, hϑ, hι, hbox⟩ := exists_center b hb
  refine Cov.mono (P' := fun x => ∃ (χ : Fin n → ℚ) (s₀ j : ℕ), (∀ i, (χ i : ℝ) ∈ Icc (0:ℝ) 1) ∧ 1 ≤ s₀ ∧
    (z.cls N γ ρ (Q q) b ι ϑ χ s₀).Mem F O x ∧ ∀ t ∈ Icc 0 (Real.exp s₀ - 1), x t ∈ E j) ?_
    fun x hx => exists_entry hx.2.1 (ωOf_pos hρ hϑ) hx.2.2 hEex
  refine Cov.exists fun χ => Cov.exists fun s₀ => Cov.exists fun j => ?_
  by_cases hstat : (∀ i, (χ i : ℝ) ∈ Icc (0:ℝ) 1) ∧ 1 ≤ s₀
  swap
  · exact Cov.of_false fun x hx => hstat ⟨hx.1, hx.2.1⟩
  have V := Frozen.valid (N := N) hn hF hz hγ hγβ hρ (hQp q) hb hϑ hι hbox hstat.1 hstat.2
  have hmain := cov_of_class V (hE j).1 (hE j).2
  -- the exponents
  have e1 : Fintype.card {a : Fin n // z.A a < 0} = n - k - k₀ := by have := hz.neg_card; omega
  have e2 : Module.finrank ℝ (stripSub z.blk z.A z.U z.Ξ) = k₀ - ℓ := by
    have := hz.dual.finrank_strip hν; rw [hz.ker_card] at this; omega
  have e3 : (βOf N - γ) * (Fintype.card {a : Fin n // z.A a < 0} : ℝ) = (βOf N - γ) * (n - k - k₀ : ℕ) := by rw [e1]
  have e4 : βOf N * (Module.finrank ℝ (stripSub z.blk z.A z.U z.Ξ) : ℝ) = βOf N * (k₀ - ℓ : ℕ) := by rw [e2]
  refine Cov.mono (Cov.le hmain (le_of_eq ?_)) fun x hx => ⟨hx.2.2.1, hx.2.2.2⟩
  show ENNReal.ofReal ((ρ + (βOf N - γ) * (Fintype.card {a : Fin n // z.A a < 0} : ℝ) +
    βOf N * (Module.finrank ℝ (stripSub z.blk z.A z.U z.Ξ) : ℝ)) / (βOf N - γ)) = _
  rw [e3, e4]

end LinearFlow
