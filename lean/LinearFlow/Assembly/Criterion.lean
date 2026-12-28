module

public import LinearFlow.Assembly.Neutral

/-!
# When no eigenvalue has a positive limit

If `k₊ = 0`, then `(1+t) D²F(x(t)) ≥ -o(1)`, and a convergent direction `ξ(t)` along which
`(1+t) D²F(x(t))[ξ(t), ξ(t)]` tends to `0` has its limit in the neutral subspace. See Section 9.3 of
the paper.
-/

@[expose] public section


open Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {n m : ℕ} {F : Point n → ℝ} {O : Set (Point n)} {x : ℝ → Point n}
variable {blk : Fin n → ℕ} {c : ℕ → Fin n} {R : Fin n → ℝ → Point n} {Rs : Fin n → Point n}
  {As : Fin n → ℝ}

/-- The quadratic form of an operator in an orthonormal frame of eigenvectors. -/
theorem quadratic_of_frame {T : Point n →L[ℝ] Point n} {Q : Fin n → Point n} {μ : Fin n → ℝ}
    (hQ : Orthonormal ℝ Q) (h : ∀ a, T (Q a) = μ a • Q a) (v : Point n) :
    ⟪T v, v⟫ = ∑ a, μ a * ⟪Q a, v⟫ ^ 2 := by
  conv_lhs => rw [frame_expand hQ v, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← frame_expand hQ v, map_smul, h, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]; ring

/-- If `k₊ = 0`, the positive parts of all eigenvalues tend to `0`. -/
theorem max_eig_tendsto (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x)
    (H : TailOf F x m blk c R Rs As)
    (hinf : ∀ i ≤ m, i ≠ 0 → Tendsto (fun s => scaleOf F c i (state x s)) atTop atTop)
    (hk : kPlus F x = 0) (a : Fin n) :
    Tendsto (fun s => max (eigOf F a (state x s)) 0) atTop (𝓝 0) := by
  classical
  have hA : ¬ 0 < As a := by
    rw [kPlus_eq hF hx H hinf, Fintype.card_eq_zero_iff] at hk
    exact fun h => hk.elim ⟨a, h⟩
  rcases eig_limit H hinf a with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
  · have := h.max (tendsto_const_nhds (x := (0:ℝ)))
    rwa [max_eq_right (not_lt.1 hA)] at this
  · exact absurd h hA
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually_le_atBot 0] with s hs using (max_eq_right hs).symm

theorem Jop_quadratic (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x) {s : ℝ} (hs : 0 ≤ s)
    (v : Point n) : ⟪Jop F (state x s) v, v⟫ =
      -((1 + (Real.exp s - 1)) * ⟪fderiv ℝ (gradient F) (x (Real.exp s - 1)) v, v⟫) := by
  rw [← scaledHessian_eq hF hx hs, scaledHessian]
  simp [inner_neg_left, inner_smul_left]

/-- If `k₊ = 0`, then `(1+t) D²F(x(t)) ≥ -ε(t)` with `ε(t) → 0`. -/
theorem hessian_lower (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x)
    (H : TailOf F x m blk c R Rs As)
    (hinf : ∀ i ≤ m, i ≠ 0 → Tendsto (fun s => scaleOf F c i (state x s)) atTop atTop)
    (hk : kPlus F x = 0) :
    ∃ ε : ℝ → ℝ, (∀ t, 0 ≤ ε t) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ t in atTop, ∀ v : Point n,
        -(ε t * ‖v‖ ^ 2) ≤ (1 + t) * ⟪fderiv ℝ (gradient F) (x t) v, v⟫ := by
  classical
  let e : ℝ → ℝ := fun s => ∑ a, max (eigOf F a (state x s)) 0
  have he : Tendsto e atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun a _ => max_eig_tendsto hF hx H hinf hk a
    simpa using this
  have he0 : ∀ s, 0 ≤ e s := fun s => Finset.sum_nonneg fun a _ => le_max_right _ _
  refine ⟨fun t => e (Real.log (1 + t)), fun t => he0 _, he.comp tendsto_log_one_add, ?_⟩
  filter_upwards [tendsto_log_one_add.eventually H.eig, tendsto_log_one_add.eventually H.orth,
    eventually_ge_atTop 0] with t h1 h2 h3 v
  have h4 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  have h5 : Real.exp (Real.log (1 + t)) - 1 = t := by rw [Real.exp_log (by linarith)]; ring
  have h6 := Jop_quadratic hF hx h4 v
  rw [h5] at h6
  have h7 := quadratic_of_frame h2 h1 v
  have h8 : ∑ a, eigOf F a (state x (Real.log (1 + t))) * ⟪R a (Real.log (1 + t)), v⟫ ^ 2 ≤
      e (Real.log (1 + t)) * ‖v‖ ^ 2 := by
    rw [frame_norm_sq h2 v]
    simp only [e, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    calc eigOf F a (state x (Real.log (1 + t))) * ⟪R a (Real.log (1 + t)), v⟫ ^ 2
        ≤ max (eigOf F a (state x (Real.log (1 + t)))) 0 * ⟪R a (Real.log (1 + t)), v⟫ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun b => ⟪R b (Real.log (1 + t)), v⟫ ^ 2)
            (fun b _ => sq_nonneg _) (Finset.mem_univ a)) (le_max_right _ _)
  rw [← h7, h6] at h8
  linarith

/-- Suppose that no eigenvalue has a positive limit. If `ξ(t)` converges and
`(1+t) D²F(x(t))[ξ(t), ξ(t)]` tends to `0`, then the limit of `ξ(t)` is a neutral vector. -/
theorem mem_neutralSubspace (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x)
    (H : TailOf F x m blk c R Rs As)
    (hinf : ∀ i ≤ m, i ≠ 0 → Tendsto (fun s => scaleOf F c i (state x s)) atTop atTop)
    (hk : kPlus F x = 0) {ξ : ℝ → Point n} {ξs : Point n} (hξ : Tendsto ξ atTop (𝓝 ξs))
    (hq : Tendsto (fun t => (1 + t) * ⟪fderiv ℝ (gradient F) (x t) (ξ t), ξ t⟫) atTop (𝓝 0)) :
    ξs ∈ neutralSubspace F x := by
  classical
  have hξ' : Tendsto (fun s => ξ (Real.exp s - 1)) atTop (𝓝 ξs) := hξ.comp tendsto_exp_sub_one
  have hin : ∀ a, Tendsto (fun s => ⟪R a s, ξ (Real.exp s - 1)⟫) atTop (𝓝 ⟪Rs a, ξs⟫) := fun a =>
    (H.R_lim a).inner hξ'
  -- the sum of the negative parts tends to zero
  have h1 : Tendsto (fun s => (1 + (Real.exp s - 1)) *
      ⟪fderiv ℝ (gradient F) (x (Real.exp s - 1)) (ξ (Real.exp s - 1)), ξ (Real.exp s - 1)⟫ +
      ∑ a, max (eigOf F a (state x s)) 0 * ⟪R a s, ξ (Real.exp s - 1)⟫ ^ 2) atTop (𝓝 0) := by
    have h2 := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun a _ =>
      (max_eig_tendsto hF hx H hinf hk a).mul ((hin a).pow 2)
    have h3 := (hq.comp tendsto_exp_sub_one).add h2
    simpa using h3
  have horth : ∀ b ∉ kerSet blk As, ⟪Rs b, ξs⟫ = 0 := by
    intro b hb
    -- the eigenvalue `b` stays below a negative constant
    obtain ⟨δ, hδ, hev⟩ : ∃ δ > 0, ∀ᶠ s in atTop, eigOf F b (state x s) ≤ -δ := by
      have hA : ¬ 0 < As b := by
        have hk' := hk
        rw [kPlus_eq hF hx H hinf, Fintype.card_eq_zero_iff] at hk'
        exact fun h => hk'.elim ⟨b, h⟩
      rcases eig_limit H hinf b with ⟨h0, h⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
      · have hneg : As b < 0 := lt_of_le_of_ne (not_lt.1 hA) fun h' => hb ⟨h0, h'⟩
        refine ⟨-(As b / 2), by linarith, ?_⟩
        filter_upwards [h.eventually_lt_const (show As b < As b / 2 by linarith)] with s hs
        linarith
      · exact absurd h hA
      · exact ⟨1, one_pos, h.eventually_le_atBot (-1)⟩
    have h2 : ∀ᶠ s in atTop, δ * ⟪R b s, ξ (Real.exp s - 1)⟫ ^ 2 ≤ (1 + (Real.exp s - 1)) *
        ⟪fderiv ℝ (gradient F) (x (Real.exp s - 1)) (ξ (Real.exp s - 1)), ξ (Real.exp s - 1)⟫ +
        ∑ a, max (eigOf F a (state x s)) 0 * ⟪R a s, ξ (Real.exp s - 1)⟫ ^ 2 := by
      filter_upwards [hev, H.eig, H.orth, eventually_ge_atTop 0] with s h3 h4 h5 h6
      have h7 := quadratic_of_frame h5 h4 (ξ (Real.exp s - 1))
      rw [Jop_quadratic hF hx h6] at h7
      have h8 : (1 + (Real.exp s - 1)) *
          ⟪fderiv ℝ (gradient F) (x (Real.exp s - 1)) (ξ (Real.exp s - 1)), ξ (Real.exp s - 1)⟫ +
          ∑ a, max (eigOf F a (state x s)) 0 * ⟪R a s, ξ (Real.exp s - 1)⟫ ^ 2 =
          ∑ a, (max (eigOf F a (state x s)) 0 - eigOf F a (state x s)) *
            ⟪R a s, ξ (Real.exp s - 1)⟫ ^ 2 := by
        simp only [sub_mul, Finset.sum_sub_distrib]; linarith
      rw [h8]
      refine le_trans ?_ (Finset.single_le_sum (f := fun a =>
        (max (eigOf F a (state x s)) 0 - eigOf F a (state x s)) * ⟪R a s, ξ (Real.exp s - 1)⟫ ^ 2)
        (fun a _ => mul_nonneg (sub_nonneg.2 (le_max_left _ _)) (sq_nonneg _)) (Finset.mem_univ b))
      exact mul_le_mul_of_nonneg_right (by linarith [le_max_right (eigOf F b (state x s)) 0]) (sq_nonneg _)
    have h3 : δ * ⟪Rs b, ξs⟫ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto (((hin b).pow 2).const_mul δ) h1 h2
    have h4 : ⟪Rs b, ξs⟫ ^ 2 ≤ 0 := by
      by_contra h; push Not at h; nlinarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 (sq_nonneg _))
  rw [neutralSubspace_eq hF hx H hinf, frame_expand H.Rs_orth ξs]
  refine Submodule.sum_mem _ fun b _ => ?_
  by_cases hb : b ∈ kerSet blk As
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ hb))
  · rw [horth b hb, zero_smul]; exact Submodule.zero_mem _

end LinearFlow
