module

public import LinearFlow.Assembly.Neutral
public import LinearFlow.Flow.Terminal

/-!
# All facts about one solution of Theorem B
-/

@[expose] public section


open Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {n ℓ k : ℕ} {S : OMinimal} {F : Point n → ℝ} {O : Set (Point n)} {𝓗 : Set (LocalFun O)}
  {x : ℝ → Point n}

/-- The decay estimate (2.3) with exponent `1/(N+1)`. -/
def Terminal (F : Point n → ℝ) (x : ℝ → Point n) (xs : Point n) (N : ℕ) (s : ℝ) : Prop :=
  ‖logTime x s - xs‖ ≤ n * Real.exp (-(((N + 1 : ℕ) : ℝ)⁻¹) * s) ∧
    ∀ j, 1 ≤ j → j ≤ n → ‖jet F j (state x s)‖ ≤ n * Real.exp (-(((N + 1 : ℕ) : ℝ)⁻¹) * s)

/-- Tameness of a convergent solution. -/
theorem tame_of_tendsto (hn : 0 < n) (hF : AnalyticOnNhd ℝ F O) (hO : IsOpen O)
    (hdef : DefinableOnBalls S F O) (hx : IsFlowLine F O x) {xs : Point n} (hxs : xs ∈ O)
    (hlim : Tendsto x atTop (𝓝 xs)) : Tame S x := by
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hxs)
  have hsub : Metric.ball xs r ⊆ O := Metric.ball_subset_closedBall.trans hrO
  exact tame_of_definable hn Metric.isOpen_ball
    (fun y hy => (hF y (hsub hy)).contDiffAt.contDiffWithinAt) (hdef xs r hrO) hx
    (hlim.eventually (Metric.ball_mem_nhds xs hr))

/-- The terminal estimate for a convergent solution, with some exponent. -/
theorem exists_terminal (hn : 0 < n) (hF : AnalyticOnNhd ℝ F O) (hO : IsOpen O)
    (hdef : DefinableOnBalls S F O) (hloj : ∀ y ∈ O, gradient F y = 0 → LojasiewiczAt F y)
    (hx : IsFlowLine F O x) {xs : Point n} (hxs : xs ∈ O) (hlim : Tendsto x atTop (𝓝 xs)) :
    ∃ N : ℕ, ∀ᶠ s in atTop, Terminal F x xs N s := by
  obtain ⟨N, hN⟩ := terminal_estimate hF hx hxs hlim (tame_of_tendsto hn hF hO hdef hx hxs hlim)
    (hloj xs hxs (gradient_limit_eq_zero hF hx hxs hlim))
  exact ⟨N, hN n⟩

/-- **The package.** For a solution of Theorem B: tameness, the spectral data of Section 4.1,
the counts `k₊ = k` and `k₀`, and the endpoint condition on `R_{*,0}(ker A_0^*)`. -/
theorem exists_package (hn : 0 < n) (hF : AnalyticOnNhd ℝ F O) (hO : IsOpen O)
    (hdef : DefinableOnBalls S F O) (hx : IsCompared F O 𝓗 k ℓ x) :
    ∃ xs ∈ O, Tendsto x atTop (𝓝 xs) ∧ Tame S x ∧
      ∃ (m : ℕ) (blk : Fin n → ℕ) (c : ℕ → Fin n) (R : Fin n → ℝ → Point n) (Rs : Fin n → Point n)
        (As : Fin n → ℝ), m ≤ n ∧ TailOf F x m blk c R Rs As ∧
        (∀ i ≤ m, i ≠ 0 → Tendsto (fun s => scaleOf F c i (state x s)) atTop atTop) ∧
        (∀ i ≤ m, ∃ χ ∈ Icc (0:ℝ) 1, Tendsto (fun s => deriv (fun s => scaleOf F c i (state x s)) s /
          scaleOf F c i (state x s)) atTop (𝓝 χ)) ∧
        (∀ i, ∀ᶠ s in atTop, DifferentiableAt ℝ (fun s => scaleOf F c i (state x s)) s) ∧
        Fintype.card {a : Fin n // 0 < As a} = k ∧ (kerSet blk As).ncard = (zeroIdx F x).ncard ∧
        EndpointCondition 𝓗 ℓ xs (Submodule.span ℝ (Rs '' kerSet blk As)) := by
  obtain ⟨xs, hxs, hlim, hend⟩ := hx.limit
  have hT := tame_of_tendsto hn hF hO hdef hx.flow hxs hlim
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hxs)
  have hsub : Metric.ball xs r ⊆ O := Metric.ball_subset_closedBall.trans hrO
  obtain ⟨m, blk, c, As, R, Rs, hmn, H, hinf, -, hχ, hobs⟩ := exists_spectralTail hn hF hO hx.flow hxs hlim
    Metric.isOpen_ball hsub (Metric.mem_ball_self hr) (hdef xs r hrO) hT
  have hinf' : ∀ i ≤ m, i ≠ 0 → Tendsto (fun s => scaleOf F c i (state x s)) atTop atTop :=
    fun i hi h0 => (hinf i hi h0).2
  refine ⟨xs, hxs, hlim, hT, m, blk, c, R, Rs, As, hmn, H, hinf', hχ,
    fun i => (hobs i).differentiableAt hT, ?_, ?_, ?_⟩
  · rw [← kPlus_eq hF hx.flow H hinf']; exact hx.count
  · rw [zeroIdx_eq hF hx.flow H hinf']
  · rw [← neutralSubspace_eq hF hx.flow H hinf']; exact hend

end LinearFlow
