module

public import LinearFlow.Assembly.Items

/-!
# Every solution of Theorem B has a code
-/

@[expose] public section


open Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {n ℓ k k₀ : ℕ} {S : OMinimal} {F : Point n → ℝ} {O : Set (Point n)} {𝓗 : Set (LocalFun O)}
  {x : ℝ → Point n}

/-- **Items (1)-(7).** The choices are made in the order of Section 5.1: pattern, endpoint data
`ν, Ξ`, ball, gap `g`, then `ε, B, η, δ` as functions of these, and finally the frame `U` and
the diagonal entries `A` close to `R_*` and `A^*`. -/
theorem exists_code (hn : 0 < n) (hF : AnalyticOnNhd ℝ F O) (hO : IsOpen O)
    (hdef : DefinableOnBalls S F O) {N : ℕ} {γ : ℝ} (hγ : 0 < γ) (hx : IsCompared F O 𝓗 k ℓ x)
    (hter : ∃ xs, Tendsto x atTop (𝓝 xs) ∧ ∀ᶠ s in atTop, Terminal F x xs N s)
    (hk₀ : (zeroIdx F x).ncard = k₀) :
    ∃ a : Code n ℓ 𝓗, (decode hn a).Static k k₀ ∧ (decode hn a).Dyn γ S F N x := by
  classical
  obtain ⟨xs, hxs, hlim, hT, m, blk, c, R, Rs, As, hmn, H, hinf, hχ, hsm, hpos, hker, h, hh𝓗, hh0, hind⟩ :=
    exists_package hn hF hO hdef hx
  obtain ⟨xs', hlim', hter⟩ := hter
  obtain rfl := tendsto_nhds_unique hlim hlim'
  -- (4) the endpoint data: `ν`
  let f : Fin ℓ → (Point n →L[ℝ] ℝ) := fun i => fderiv ℝ (h i).toFun xs
  obtain ⟨ν₀, hν₀, hdual₀⟩ := exists_dualBound (f := f) hind
  obtain ⟨iν, hiν⟩ := exists_nat_one_div_lt (show 0 < ν₀ / 2 by positivity)
  obtain ⟨ν, hνdef⟩ : ∃ ν, ν = 1 / ((iν : ℝ) + 1) := ⟨_, rfl⟩
  have hν : 0 < ν := by rw [hνdef]; positivity
  have hνν₀ : ν ≤ ν₀ - ν := by rw [← hνdef] at hiν; linarith
  have hδh := δhOf_pos (n := n) hν
  -- the matrix `Ξ`
  obtain ⟨iΞ, hiΞ⟩ := (TopologicalSpace.denseRange_denseSeq (Point n →L[ℝ] Point ℓ)).exists_dist_lt
    (toPointL f) (show 0 < δhOf n ν / 2 by positivity)
  obtain ⟨Ξ, hΞdef⟩ : ∃ Ξ, Ξ = TopologicalSpace.denseSeq (Point n →L[ℝ] Point ℓ) iΞ := ⟨_, rfl⟩
  rw [← hΞdef, dist_eq_norm] at hiΞ
  -- the ball
  have hnear : ∀ᶠ y in 𝓝 xs, y ∈ O ∧ (∀ i, y ∈ (h i).dom) ∧
      ‖toPointL (fun i => fderiv ℝ (h i).toFun y) - toPointL f‖ < δhOf n ν / 2 := by
    have a1 : ∀ᶠ y in 𝓝 xs, y ∈ O := hO.mem_nhds hxs
    have a2 : ∀ᶠ y in 𝓝 xs, ∀ i, y ∈ (h i).dom :=
      eventually_all.2 fun i => (h i).isOpen_dom.mem_nhds (hh0 i).1
    refine a1.and (a2.and ?_)
    have h1 : Tendsto (fun y => ∑ i, ‖fderiv ℝ (h i).toFun y - f i‖) (𝓝 xs) (𝓝 0) := by
      have h2 : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)),
          Tendsto (fun y => ‖fderiv ℝ (h i).toFun y - f i‖) (𝓝 xs) (𝓝 0) := fun i _ => by
        have h3 : ContinuousAt (fderiv ℝ (h i).toFun) xs :=
          ((h i).contDiffOn.continuousOn_fderiv_of_isOpen (h i).isOpen_dom le_rfl).continuousAt
            ((h i).isOpen_dom.mem_nhds (hh0 i).1)
        exact tendsto_iff_norm_sub_tendsto_zero.1 h3
      simpa using tendsto_finsetSum _ h2
    filter_upwards [h1.eventually_lt_const (show 0 < δhOf n ν / 2 by positivity)] with y hy
    exact (norm_toPointL_sub_le _ _).trans_lt hy
  obtain ⟨r, hr, hrnear⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  obtain ⟨jr, hjr⟩ := exists_nat_one_div_lt (show 0 < r / 3 by positivity)
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀, r₀ = 1 / ((jr : ℝ) + 1) := ⟨_, rfl⟩
  have hr₀ : 0 < r₀ := by rw [hr₀def]; positivity
  rw [← hr₀def] at hjr
  obtain ⟨iy, hiy⟩ := (TopologicalSpace.denseRange_denseSeq (Point n)).exists_dist_lt xs hr₀
  obtain ⟨y₀, hy₀def⟩ : ∃ y₀, y₀ = TopologicalSpace.denseSeq (Point n) iy := ⟨_, rfl⟩
  rw [← hy₀def] at hiy
  have hball : ∀ y ∈ Metric.closedBall y₀ r₀, y ∈ Metric.ball xs r := fun y hy => by
    rw [Metric.mem_ball]
    have h1 := Metric.mem_closedBall.1 hy
    have h2 := dist_triangle y y₀ xs
    rw [dist_comm y₀ xs] at h2; linarith
  -- (5) the gap
  have hgap : ∀ᶠ j : ℕ in atTop, ∀ a, As a ≠ 0 → 2 * (1 / ((j : ℝ) + 1)) ≤ |As a| ∧
      |As a| ≤ 1 / (2 * (1 / ((j : ℝ) + 1))) := by
    refine eventually_all.2 fun a => ?_
    by_cases ha : As a = 0
    · exact Eventually.of_forall fun j h => absurd ha h
    · have h1 : Tendsto (fun j : ℕ => 2 * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
      have h2 : Tendsto (fun j : ℕ => 1 / (2 * (1 / ((j : ℝ) + 1)))) atTop atTop := by
        have h3 : Tendsto (fun j : ℕ => ((j : ℝ) + 1) / 2) atTop atTop :=
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
        refine h3.congr fun j => ?_
        have : (0:ℝ) < (j:ℝ) + 1 := by positivity
        field_simp
      filter_upwards [h1.eventually_lt_const (abs_pos.2 ha), h2.eventually_ge_atTop |As a|] with j h3 h4 _
      exact ⟨h3.le, h4⟩
  obtain ⟨ig, hig⟩ := hgap.exists
  obtain ⟨g, hgdef⟩ : ∃ g, g = 1 / ((ig : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hgdef] at hig
  have hg : 0 < g := by rw [hgdef]; positivity
  -- (5), (6): the parameters that are functions of `ν, Ξ, g, γ`
  have hκ := κOf_pos hν (norm_nonneg Ξ)
  have hε := εOf_pos (n := n) hγ hg hκ
  have hη := ηOf_pos (n := n) hε hν (norm_nonneg Ξ)
  -- (7) Lemma 4.1, then the frame and the diagonal entries
  obtain ⟨δ₁, hδ₁, hest⟩ := H.differential_estimate hη
  obtain ⟨iU, hiU⟩ := (TopologicalSpace.denseRange_denseSeq {R : Fin n → Point n // Orthonormal ℝ R}).exists_dist_lt
    ⟨Rs, H.Rs_orth⟩ (show 0 < min δ₁ (ν / (2 * (‖toPointL f‖ + 1) * (n + 1))) by positivity)
  obtain ⟨U, hUdef⟩ : ∃ U, U = TopologicalSpace.denseSeq {R : Fin n → Point n // Orthonormal ℝ R} iU := ⟨_, rfl⟩
  rw [← hUdef] at hiU
  have hUa : ∀ a, ‖U.1 a - Rs a‖ < min δ₁ (ν / (2 * (‖toPointL f‖ + 1) * (n + 1))) := fun a => by
    have h1 : dist Rs U.1 < min δ₁ (ν / (2 * (‖toPointL f‖ + 1) * (n + 1))) := hiU
    rw [← dist_eq_norm, dist_comm]
    exact (dist_le_pi_dist Rs U.1 a).trans_lt h1
  choose q hq1 hq2 hq3 hq4 hq5 using fun a => exists_rat_entry hg hδ₁ (hig a)
  -- the code
  let a : Code n ℓ 𝓗 := ((m, blk, fun j => c (j + 1)), ((fun i => ⟨h i, hh𝓗 i⟩), (iy, jr), iΞ), (iν, ig), iU, q)
  have e_c : ∀ i ≤ m, ∀ p, scaleOf F (extC hn fun j => c (j + 1)) i p = scaleOf F c i p := by
    intro i hi p
    unfold scaleOf
    split_ifs with h0
    · rfl
    · have h1 : i - 1 < n := by omega
      have h2 : i - 1 + 1 = i := by omega
      simp only [extC, h1, dite_true, h2]
  have eK : kerSet blk (fun i => (q i : ℝ)) = kerSet blk As := by
    ext b; exact and_congr_right fun _ => hq2 b
  have hdec : decode hn a = ⟨m, blk, extC hn fun j => c (j + 1), h, y₀, r₀, Ξ, ν, g, U.1, fun i => (q i : ℝ)⟩ := by
    simp only [decode, a, hy₀def, hr₀def, hΞdef, hνdef, hgdef, hUdef]
  refine ⟨a, ?_, ?_⟩
  · rw [hdec]
    refine
      { ball_sub := fun y hy => (hrnear y (hball y hy)).1
        ball_dom := fun i y hy => (hrnear y (hball y hy)).2.1 i
        blk_le := H.blk_le
        m_le := hmn
        ν_pos := hν
        g_pos := hg
        gap := hq4
        bdd := hq5
        inv := fun b hb => fun h0 => H.As_ne b hb ((hq2 b).1 h0)
        orth := U.2
        dual := ?_
        endpoint := fun y hy => ?_
        neg_card := ?_
        ker_card := ?_ }
    · -- the least singular value survives the approximation
      show DualBound blk (fun i => (q i : ℝ)) U.1 Ξ ν
      have h1 : DualBound blk (fun i => (q i : ℝ)) Rs (toPointL f) ν₀ := by
        unfold DualBound; rw [eK]; exact hdual₀
      refine h1.perturb (le_trans (comp_zeroPartL_sub_le U.2 _ _) (le_trans ?_ hνν₀))
      have h2 : ‖Ξ - toPointL f‖ ≤ ν / 2 := by
        rw [norm_sub_rev]; have := δhOf_le (n := n) hν; linarith
      have h3 : ‖toPointL f‖ * ∑ b, ‖U.1 b - Rs b‖ ≤ ν / 2 := by
        have h4 : ∑ b, ‖U.1 b - Rs b‖ ≤ n * (ν / (2 * (‖toPointL f‖ + 1) * (n + 1))) := by
          refine (Finset.sum_le_sum fun b _ => ((hUa b).le.trans (min_le_right _ _))).trans ?_
          simp
        have h5 : ‖toPointL f‖ * (n * (ν / (2 * (‖toPointL f‖ + 1) * (n + 1)))) =
            ν / 2 * ((‖toPointL f‖ / (‖toPointL f‖ + 1)) * (n / (n + 1))) := by
          have := norm_nonneg (toPointL f)
          field_simp
        have h6 : ‖toPointL f‖ / (‖toPointL f‖ + 1) ≤ 1 :=
          (div_le_one (by positivity)).2 (by linarith)
        have h7 : (n:ℝ) / (n + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        calc ‖toPointL f‖ * ∑ b, ‖U.1 b - Rs b‖
            ≤ ‖toPointL f‖ * (n * (ν / (2 * (‖toPointL f‖ + 1) * (n + 1)))) := by gcongr
          _ = ν / 2 * ((‖toPointL f‖ / (‖toPointL f‖ + 1)) * (n / (n + 1))) := h5
          _ ≤ ν / 2 * (1 * 1) := by gcongr
          _ = ν / 2 := by ring
      linarith
    · have h1 := (hrnear y (hball y (Metric.ball_subset_closedBall hy))).2.2
      have h2 := norm_add_le (toPointL (fun i => fderiv ℝ (h i).toFun y) - toPointL f) (toPointL f - Ξ)
      rw [sub_add_sub_cancel] at h2
      show ‖toPointL (fun i => fderiv ℝ (h i).toFun y) - Ξ‖ ≤ δhOf n ν
      linarith
    · have h1 := card_signs (blk := blk) (A := As) H.As_ne
      have h2 : Fintype.card {b : Fin n // ((q b : ℝ)) < 0} = Fintype.card {b : Fin n // As b < 0} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun b => hq3 b)
      show Fintype.card {b : Fin n // ((q b : ℝ)) < 0} + k + k₀ = n
      rw [h2, ← hpos, ← hk₀, ← hker]; exact h1
    · show (kerSet blk fun i => (q i : ℝ)).ncard = k₀
      rw [eK, hker, hk₀]
  · rw [hdec]
    refine
      { flow := hx.flow
        tame := hT
        limit := ⟨xs, Metric.mem_ball.2 hiy, hlim, fun i => (hh0 i).2, hter⟩
        diff := ?_
        inf := fun i hi h0 => (hinf i hi h0).congr fun s => (e_c i hi _).symm
        slope := fun i hi => ?_
        smooth := fun i hi => ?_ }
    · filter_upwards [hest] with s hs μ hμ ξ
      have h1 := hs U.1 (fun i => (q i : ℝ)) (fun b => (hUa b).trans_le (min_le_left _ _)) hq1 μ
        (hμ.congr fun i hi => e_c i hi _) ξ
      exact h1.congr fun i hi => (e_c i hi _).symm
    · have h1 : (fun s => scaleOf F (extC hn fun j => c (j + 1)) i (state x s)) =
          fun s => scaleOf F c i (state x s) := funext fun s => e_c i hi _
      show ∃ χ ∈ Icc (0:ℝ) 1, Tendsto (fun s =>
        deriv (fun s => scaleOf F (extC hn fun j => c (j + 1)) i (state x s)) s /
          scaleOf F (extC hn fun j => c (j + 1)) i (state x s)) atTop (𝓝 χ)
      rw [h1]
      simpa only [e_c i hi] using hχ i hi
    · have h1 : (fun s => scaleOf F (extC hn fun j => c (j + 1)) i (state x s)) =
          fun s => scaleOf F c i (state x s) := funext fun s => e_c i hi _
      show ∀ᶠ s in atTop, DifferentiableAt ℝ (fun s => scaleOf F (extC hn fun j => c (j + 1)) i (state x s)) s
      rw [h1]; exact hsm i

end LinearFlow
