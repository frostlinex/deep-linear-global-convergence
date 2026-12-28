module

public import LinearFlow.Packing.ClassData
public import LinearFlow.Packing.Dimension
public import LinearFlow.Packing.Grid

/-!
# Section 6: covering one class
-/

@[expose] public section


open Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace NNReal

noncomputable section
namespace LinearFlow

variable {n ℓ : ℕ} {F : Point n → ℝ} {O : Set (Point n)} {c : ClassData n ℓ}

/-- The subspace on which the strip coordinates at the horizon live. -/
abbrev ClassData.strip (c : ClassData n ℓ) : Submodule ℝ (Point n) :=
  stripSub c.D.blk c.D.A c.D.U c.Ξ

/-- Two solutions of a class with the same divisor curve, whose negative coordinates agree at
the entry time up to `ς₀ = e^{-(β-γ)T}` and whose strip coordinates agree at the horizon up to
`n ς₁`, `ς₁ = e^{-βT}`, are `C ς₀`-close at the entry time. -/
theorem ClassData.diam_bound (V : c.Valid F O) : ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (T : ℕ) (lam : Fin n → ℝ → ℝ),
    (∀ i, Continuous (lam i)) → (∀ i, ∀ s ∈ Ico c.s₀ (c.s₀ + T), ∃ d : ℝ, |d| ≤ 3 ∧
      HasDerivWithinAt (lam i) d (Ici s) s) →
    ∀ x x' : ℝ → Point n, c.Mem F O x → c.Mem F O x' → c.Follows F lam T x → c.Follows F lam T x' →
      (∀ a, c.D.A a < 0 → |ycurve F c.D c.ι lam x' c.s₀ a - ycurve F c.D c.ι lam x c.s₀ a| ≤
        Real.exp (-(c.β - c.γ) * T)) →
      ‖c.strip.starProjection (ycurve F c.D c.ι lam x' (c.s₀ + T) - ycurve F c.D c.ι lam x (c.s₀ + T))‖ ≤
        n * Real.exp (-c.β * T) →
      ‖logTime x' c.s₀ - logTime x c.s₀‖ ≤ C₃ * Real.exp (-(c.β - c.γ) * T) := by
  classical
  have hκ := V.κ_pos
  have hg := V.g_pos
  have hν := V.ν_pos
  have hδ := V.δh_nonneg
  have hs₀ : 0 < c.s₀ := by linarith [V.s₀_ge]
  let c₁ : ℝ := 2 * n
  let c₂ : ℝ := 2 * n * (‖c.Ξ‖ + c.δh)
  let C₂ : ℝ := 2 * (c₁ * (1 + 1 / c.g) + (c₂ + ‖c.Ξ‖ * (c₁ / c.g)) / c.ν)
  have hC₂ : 0 ≤ C₂ := by positivity
  let C₄ : ℝ := n / c.κ + (2 * n + C₂)
  have hC₄ : 0 ≤ C₄ := by positivity
  refine ⟨2 * ((n + 1) * (C₄ + n)) + 1, by positivity, ?_⟩
  intro T lam hlc hld x x' hx hx' hf hf' hneg hstrip
  set ς₀ := Real.exp (-(c.β - c.γ) * T) with hς₀
  have hς₀pos : 0 < ς₀ := Real.exp_pos _
  let Y : ℝ → Point n := fun s => ycurve F c.D c.ι lam x' s - ycurve F c.D c.ι lam x s
  have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
  have hs₀I : c.s₀ ∈ Icc c.s₀ (c.s₀ + T) := ⟨le_rfl, by linarith⟩
  have hs₁I : c.s₀ + T ∈ Icc c.s₀ (c.s₀ + T) := ⟨by linarith, le_rfl⟩
  have hpair : ∀ s ∈ Icc c.s₀ (c.s₀ + T), PairEst c.D c.ε (logTime x' s - logTime x s) (Y s)
      (wcurve F c.D c.ι lam x' s - wcurve F c.D c.ι lam x s) := fun s hs =>
    hx.pairEst V hx' hf hf' hs
  by_cases hzero : ∃ s ∈ Icc c.s₀ (c.s₀ + T), Y s = 0
  · -- the two solutions meet
    obtain ⟨s, hs, hYs⟩ := hzero
    have h1 := (hpair s hs).size
    rw [hYs, norm_zero, mul_zero] at h1
    have h2 : logTime x s = logTime x' s := (sub_eq_zero.1 (norm_le_zero_iff.1 h1)).symm
    rw [hx.eq_of_meet V hx' hs.1 h2, sub_self, norm_zero]
    positivity
  push Not at hzero
  set p₀ := pMax c.D.blk c.D.A c.D.m (Y c.s₀) with hp₀
  have hp₀0 : 0 ≤ p₀ := pMax_nonneg _
  -- the negative parts at the entry time
  have hv : ∀ i, negN c.D.blk c.D.A i (Y c.s₀) ≤ n * ς₀ := by
    intro i
    refine (norm_le_sum_abs _).trans ?_
    calc ∑ a, |coordProj (negSet c.D.blk c.D.A i) (Y c.s₀) a| ≤ ∑ _a : Fin n, ς₀ := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [coordProj_apply]
          split_ifs with ha
          · exact hneg a ha.2
          · rw [abs_zero]; exact hς₀pos.le
      _ = n * ς₀ := by simp
  -- the bound for `p(s₀)`
  have hpb : p₀ ≤ C₄ * ς₀ := by
    by_cases hcone : InCone c.D.blk c.D.A c.D.m c.κ (Y c.s₀)
    · -- the pair starts in the cone
      have hYc : ContinuousOn Y (Icc c.s₀ (c.s₀ + T)) :=
        (ycurve_continuousOn V.analytic hx'.flow V.ι_pos hlc hs₀).sub
          (ycurve_continuousOn V.analytic hx.flow V.ι_pos hlc hs₀)
      have hdyn : ∀ s ∈ Ico c.s₀ (c.s₀ + T), PairDyn c.D.blk c.D.A c.D.m c.ε Y s := fun s hs =>
        pairDyn_of_pairEst V.analytic hx.flow hx'.flow V.ι_pos V.m_le V.ε_pos V.Bd_one V.Bd_large
          (hs₀.trans_le hs.1) (fun i => hld i s hs) (hpair s ⟨hs.1, hs.2.le⟩)
      have hinv := cone_invariant V.blk_le V.m_le V.g_pos V.κ_pos V.κ_le V.ε_pos V.gap V.inv V.ε_lt V.ε_le
        hYc hzero hdyn hcone (c.s₀ + T) hs₁I
      set b := Real.exp (-c.β * (c.s₀ + T)) with hb
      have hb0 : 0 ≤ b := (Real.exp_pos _).le
      have hβ : 0 < c.β := V.γ_pos.trans V.γ_lt
      have hbς : b ≤ Real.exp (-c.β * T) := Real.exp_le_exp.2 (by nlinarith)
      have hjet : ∀ y : ℝ → Point n, c.Mem F O y → ∀ j, 1 ≤ j → j ≤ n →
          ‖jet F j (state y (c.s₀ + T))‖ ≤ n * b := fun y hy j h1 h2 => by
        obtain ⟨ys, -, -, h3⟩ := hy.limit
        exact (h3 _ hs₁I.1).2 j h1 h2
      have hyb : ∀ i, 1 ≤ i → i ≤ c.D.m → ‖blockPart c.D.blk i (Y (c.s₀ + T))‖ ≤ c₁ * b := by
        intro i h1 h2
        have h3 := (hx.norm_y_block V hf hs₁I i).trans (hjet x hx i h1 (h2.trans V.m_le))
        have h4 := (hx'.norm_y_block V hf' hs₁I i).trans (hjet x' hx' i h1 (h2.trans V.m_le))
        have h5 : blockPart c.D.blk i (Y (c.s₀ + T)) =
            blockPart c.D.blk i (ycurve F c.D c.ι lam x' (c.s₀ + T)) -
              blockPart c.D.blk i (ycurve F c.D c.ι lam x (c.s₀ + T)) := by
          rw [blockPart_eq, blockPart_eq, blockPart_eq, ← map_sub]
        rw [h5]
        refine (norm_sub_le _ _).trans ?_
        simp only [c₁]; linarith
      have hwb : ‖blockPart c.D.blk 0 (wcurve F c.D c.ι lam x' (c.s₀ + T) -
          wcurve F c.D c.ι lam x (c.s₀ + T))‖ ≤ c₁ * b := by
        have h3 := (hx.norm_w_block V hf hs₁I 0).trans (hjet x hx 1 le_rfl V.n_pos)
        have h4 := (hx'.norm_w_block V hf' hs₁I 0).trans (hjet x' hx' 1 le_rfl V.n_pos)
        rw [blockPart_eq, map_sub, ← blockPart_eq, ← blockPart_eq]
        refine (norm_sub_le _ _).trans ?_
        simp only [c₁]; linarith
      have hhor := horizon_estimate V.frame V.blk_le V.m_le V.g_pos V.κ_pos V.κ_le V.ε_pos V.ν_pos
        V.η_nonneg V.δh_nonneg V.gap V.ε_le c.Ξ V.δh_le V.κ_Ξ V.η_Ξ V.sing (hpair _ hs₁I) hinv.1 hb0
        (by positivity : 0 ≤ c₁) hyb hwb (hx.endpoint_bound V hx' hs₁I.1)
      have hp₁ : pMax c.D.blk c.D.A c.D.m (Y (c.s₀ + T)) ≤ (2 * n + C₂) * Real.exp (-c.β * T) := by
        refine hhor.trans ?_
        have h1 : C₂ * b ≤ C₂ * Real.exp (-c.β * T) := mul_le_mul_of_nonneg_left hbς hC₂
        have h2 : 2 * ‖c.strip.starProjection (Y (c.s₀ + T))‖ ≤ 2 * (n * Real.exp (-c.β * T)) := by
          gcongr
        calc _ ≤ 2 * (n * Real.exp (-c.β * T)) + C₂ * Real.exp (-c.β * T) := add_le_add h2 h1
          _ = _ := by ring
      have h1 := hinv.2.trans hp₁
      rw [add_sub_cancel_left] at h1
      have h2 : p₀ ≤ (2 * n + C₂) * ς₀ := by
        have h3 : Real.exp (-c.γ * T) * p₀ ≤ Real.exp (-c.γ * T) * ((2 * n + C₂) * ς₀) := by
          refine h1.trans (le_of_eq ?_)
          have h4 : Real.exp (-c.β * T) = Real.exp (-c.γ * T) * ς₀ := by
            rw [hς₀, ← Real.exp_add]; ring_nf
          rw [h4]; ring
        exact le_of_mul_le_mul_left h3 (Real.exp_pos _)
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ hς₀pos.le)
      simp only [C₄]
      have : 0 ≤ (n:ℝ) / c.κ := by positivity
      linarith
    · -- the pair starts outside the cone
      simp only [InCone, not_forall, not_le] at hcone
      obtain ⟨i, _, hi⟩ := hcone
      have h1 : c.κ * p₀ ≤ n * ς₀ := hi.le.trans (hv i)
      have h2 : p₀ ≤ n / c.κ * ς₀ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hκ]; linarith
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ hς₀pos.le)
      simp only [C₄]; linarith [show (0:ℝ) ≤ 2 * n by positivity]
  -- from `p` and `v` to `Δy` and `Δx`
  have hY0 : ‖Y c.s₀‖ ≤ (n + 1) * (C₄ + n) * ς₀ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_blocks (A := c.D.A) V.blk_le]
    have h1 : ∀ i ∈ Finset.range (c.D.m + 1), posN c.D.blk c.D.A i (Y c.s₀) ^ 2 +
        negN c.D.blk c.D.A i (Y c.s₀) ^ 2 ≤ ((C₄ + n) * ς₀) ^ 2 := by
      intro i hi
      have h2 := (posN_le_pMax (blk := c.D.blk) (A := c.D.A) (m := c.D.m) (by simp at hi; omega) (Y c.s₀)).trans hpb
      have h3 := hv i
      have h4 : 0 ≤ posN c.D.blk c.D.A i (Y c.s₀) := norm_nonneg _
      have h5 : 0 ≤ negN c.D.blk c.D.A i (Y c.s₀) := norm_nonneg _
      have h6 : posN c.D.blk c.D.A i (Y c.s₀) + negN c.D.blk c.D.A i (Y c.s₀) ≤ (C₄ + n) * ς₀ := by
        linarith
      nlinarith [mul_nonneg h4 h5]
    calc _ ≤ ∑ _i ∈ Finset.range (c.D.m + 1), ((C₄ + n) * ς₀) ^ 2 := Finset.sum_le_sum h1
      _ = (c.D.m + 1) * ((C₄ + n) * ς₀) ^ 2 := by simp
      _ ≤ (n + 1) ^ 2 * ((C₄ + n) * ς₀) ^ 2 := by
          have h2 : (c.D.m : ℝ) ≤ n := by exact_mod_cast V.m_le
          gcongr
          nlinarith [show (0:ℝ) ≤ n by positivity]
      _ = _ := by ring
  have h1 := (hpair _ hs₀I).size
  calc ‖logTime x' c.s₀ - logTime x c.s₀‖ ≤ 2 * ‖Y c.s₀‖ := h1
    _ ≤ 2 * ((n + 1) * (C₄ + n) * ς₀) := by gcongr
    _ ≤ _ := by nlinarith

/-- The strip projection is controlled by finitely many coordinates. -/
theorem norm_starProjection_le {K : Submodule ℝ (Point n)} {d : ℕ} (e : OrthonormalBasis (Fin d) ℝ K)
    (y : Point n) {r : ℝ} (h : ∀ j, |⟪(e j : Point n), y⟫| ≤ r) : ‖K.starProjection y‖ ≤ d * r := by
  let u : K := K.orthogonalProjectionOnto y
  have h1 : K.starProjection y = (u : Point n) := rfl
  have h2 : ∀ j, ⟪e j, u⟫ = ⟪(e j : Point n), y⟫ := fun j =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (e j) y
  rw [h1, Submodule.norm_coe]
  calc ‖u‖ = ‖∑ j, ⟪e j, u⟫ • e j‖ := by rw [e.sum_repr' u]
    _ ≤ ∑ j, ‖⟪e j, u⟫ • e j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, r := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, e.orthonormal.1 j, mul_one, Real.norm_eq_abs, h2]
        exact h j
    _ = d * r := by simp

end LinearFlow
