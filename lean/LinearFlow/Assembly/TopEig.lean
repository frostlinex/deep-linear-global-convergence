module

public import LinearFlow.Defs
public import LinearFlow.Assembly.Criterion
public import LinearFlow.Assembly.Package

/-!
# The largest eigenvalue along a convergent solution

`topEig F x t` is the largest eigenvalue `λ(t)` of `-(1+t) D²F(x(t))` that appears in Theorem A.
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

theorem scaledHessian_symmetric (hF : AnalyticOnNhd ℝ F O) {t : ℝ} (ht : x t ∈ O) :
    (scaledHessian F x t : Point n →ₗ[ℝ] Point n).IsSymmetric := by
  intro v w
  show ⟪scaledHessian F x t v, w⟫ = ⟪v, scaledHessian F x t w⟫
  have hsymm : IsSymmSndFDerivAt ℝ F (x t) :=
    ((hF _ ht).contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  simp only [scaledHessian, _root_.neg_apply, _root_.smul_apply, inner_neg_left, inner_neg_right,
    inner_smul_left, inner_smul_right, conj_trivial]
  rw [inner_hessian hF ht, real_inner_comm, inner_hessian hF ht, hsymm.eq v w]

theorem ordEig_antitone {T : Point n →L[ℝ] Point n} (h : (T : Point n →ₗ[ℝ] Point n).IsSymmetric) :
    Antitone (ordEig T) := by
  rw [ordEig_eq h]; exact h.eigenvalues_antitone _

/-- The largest eigenvalue is the first one in the decreasing order. -/
theorem isGreatest_ordEig (hn : 0 < n) {T : Point n →L[ℝ] Point n}
    (h : (T : Point n →ₗ[ℝ] Point n).IsSymmetric) :
    IsGreatest {μ : ℝ | ∃ v : Point n, v ≠ 0 ∧ T v = μ • v} (ordEig T ⟨0, hn⟩) := by
  let b := h.eigenvectorBasis finrank_euclideanSpace_fin
  have hb : ∀ a, T (b a) = ordEig T a • b a := fun a => by
    rw [ordEig_eq h]; exact h.apply_eigenvectorBasis finrank_euclideanSpace_fin a
  constructor
  · exact ⟨b ⟨0, hn⟩, b.orthonormal.ne_zero _, hb _⟩
  · rintro μ ⟨v, hv, hTv⟩
    have h1 := quadratic_of_frame b.orthonormal hb v
    rw [hTv, inner_smul_left, real_inner_self_eq_norm_sq] at h1
    have h2 : ∑ a, ordEig T a * ⟪b a, v⟫ ^ 2 ≤ ordEig T ⟨0, hn⟩ * ‖v‖ ^ 2 := by
      rw [frame_norm_sq b.orthonormal v, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right (ordEig_antitone h (Fin.mk_le_of_le_val (Nat.zero_le _))) (sq_nonneg _)
    rw [← h1] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)

theorem topEig_eq (hn : 0 < n) (hF : AnalyticOnNhd ℝ F O) {t : ℝ} (ht : x t ∈ O) :
    topEig F x t = lam F x ⟨0, hn⟩ t :=
  (isGreatest_ordEig hn (scaledHessian_symmetric hF ht)).csSup_eq

/-- Proposition 2.1(c): every ordered eigenvalue has a limit in `[-∞, ∞]`. -/
theorem exists_lam_limit (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x)
    (H : TailOf F x m blk c R Rs As)
    (hinf : ∀ i ≤ m, i ≠ 0 → Tendsto (fun s => scaleOf F c i (state x s)) atTop atTop) (a : Fin n) :
    ∃ L : EReal, Tendsto (fun t => (lam F x a t : EReal)) atTop (𝓝 L) := by
  have h2 : ∀ L : EReal, Tendsto (fun t => (lam F x a t : EReal)) atTop (𝓝 L) ↔
      Tendsto (fun s => (eigOf F a (state x s) : EReal)) atTop (𝓝 L) := fun L =>
    tendsto_time_iff fun s hs => by rw [lam_eq hF hx a hs]
  simp only [h2]
  rcases eig_limit H hinf a with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
  · exact ⟨_, EReal.tendsto_coe.2 h⟩
  · exact ⟨⊤, EReal.tendsto_coe_nhds_top_iff.2 h⟩
  · exact ⟨⊥, EReal.tendsto_coe_nhds_bot_iff.2 h⟩

theorem lam_le_top (hn : 0 < n) (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x) (a : Fin n) {t : ℝ}
    (ht : 0 ≤ t) : lam F x a t ≤ lam F x ⟨0, hn⟩ t :=
  ordEig_antitone (scaledHessian_symmetric hF (hx.mem t ht)) (Fin.mk_le_of_le_val (Nat.zero_le _))

/-- If `k₊ ≥ 1`, the largest eigenvalue has a positive limit. -/
theorem top_limit_pos (hn : 0 < n) (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x)
    (H : TailOf F x m blk c R Rs As)
    (hinf : ∀ i ≤ m, i ≠ 0 → Tendsto (fun s => scaleOf F c i (state x s)) atTop atTop)
    (hk : kPlus F x ≠ 0) :
    ∃ L : EReal, 0 < L ∧ Tendsto (fun t => (topEig F x t : EReal)) atTop (𝓝 L) := by
  obtain ⟨a, L', hL', hlim'⟩ : ∃ a : Fin n, ∃ L : EReal, 0 < L ∧
      Tendsto (fun t => (lam F x a t : EReal)) atTop (𝓝 L) := by
    by_contra h
    refine hk ?_
    rw [kPlus, Set.ncard_eq_zero (Set.toFinite _)]
    ext a
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h' => h ⟨a, h'⟩
  obtain ⟨L, hlim⟩ := exists_lam_limit hF hx H hinf ⟨0, hn⟩
  refine ⟨L, hL'.trans_le ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto hlim' hlim ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact EReal.coe_le_coe_iff.2 (lam_le_top hn hF hx a ht)
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [topEig_eq hn hF (hx.mem t ht)]

/-- If `k₊ = 0` and some eigenvalue has the limit `0`, the largest eigenvalue tends to `0`. -/
theorem top_limit_zero (hn : 0 < n) (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x)
    (H : TailOf F x m blk c R Rs As)
    (hinf : ∀ i ≤ m, i ≠ 0 → Tendsto (fun s => scaleOf F c i (state x s)) atTop atTop)
    (hk : kPlus F x = 0) {b : Fin n} (hb : b ∈ zeroIdx F x) : Tendsto (topEig F x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => max (lam F x ⟨0, hn⟩ t) 0) atTop (𝓝 0) :=
    (tendsto_time_iff fun s hs => by rw [lam_eq hF hx _ hs]).2 (max_eig_tendsto hF hx H hinf hk ⟨0, hn⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [topEig_eq hn hF (hx.mem t ht)]; exact lam_le_top hn hF hx b ht
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [topEig_eq hn hF (hx.mem t ht)]; exact le_max_left _ _

/-- The spectral data of a convergent solution. -/
theorem exists_tail {S : OMinimal} (hn : 0 < n) (hF : AnalyticOnNhd ℝ F O) (hO : IsOpen O)
    (hdef : DefinableOnBalls S F O) (hx : IsFlowLine F O x) {xs : Point n} (hxs : xs ∈ O)
    (hlim : Tendsto x atTop (𝓝 xs)) :
    ∃ (m : ℕ) (blk : Fin n → ℕ) (c : ℕ → Fin n) (R : Fin n → ℝ → Point n) (Rs : Fin n → Point n)
      (As : Fin n → ℝ), TailOf F x m blk c R Rs As ∧
      (∀ i ≤ m, i ≠ 0 → Tendsto (fun s => scaleOf F c i (state x s)) atTop atTop) := by
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hxs)
  have hsub : Metric.ball xs r ⊆ O := Metric.ball_subset_closedBall.trans hrO
  obtain ⟨m, blk, c, As, R, Rs, -, H, hinf, -⟩ := exists_spectralTail hn hF hO hx hxs hlim
    Metric.isOpen_ball hsub (Metric.mem_ball_self hr) (hdef xs r hrO)
    (tame_of_tendsto hn hF hO hdef hx hxs hlim)
  exact ⟨m, blk, c, R, Rs, As, H, fun i hi h0 => (hinf i hi h0).2⟩

end LinearFlow
