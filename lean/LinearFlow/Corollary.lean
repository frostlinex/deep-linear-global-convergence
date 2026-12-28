module

public import LinearFlow.TheoremA
public import LinearFlow.Chart.Directions

/-!
# Corollary 1.1: the two conjectures

The statements follow the wording of the cited arXiv versions. Both conjectures have assumptions that
Theorem A does not need. "Converges" includes that the solution exists for all `t ≥ 0`. It is unique by
`flow_exists_and_converges`.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp MeasureTheory
open DefinableGradient

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ} {N p : ℕ}

/-- For almost every initial tuple the solution exists for all `t ≥ 0` and converges to a global minimizer. -/
theorem exists_flow_to_globalMin_ae (hN : 2 ≤ N) (hd : ∀ i ≤ N, 1 ≤ d i) (X : Matrix (Fin (d 0)) (Fin p) ℝ)
    (Y : Matrix (Fin (d N)) (Fin p) ℝ) :
    ∀ᵐ W₀ ∂(volume : Measure (Point (nPar d N))), ∃ x, IsFlowLine (loss X Y) univ x ∧ x 0 = W₀ ∧
      ∃ Ws, Tendsto x atTop (𝓝 Ws) ∧ IsGlobalMin X Y Ws := by
  filter_upwards [global_convergence_ae hN hd X Y] with W₀ h
  obtain ⟨x, hx, hx0, -, -⟩ := flow_exists_and_converges hN X Y W₀
  obtain ⟨Ws, h1, h2, -⟩ := h x hx hx0
  exact ⟨x, hx, hx0, Ws, h1, h2⟩

/-- **Conjecture 41(a) of Bah, Rauhut, Terstiege and Westdickenberg** (arXiv:1910.05505v5). If `X Xᵀ` has full rank and
`N > 2`, then for almost all initial values the flow `W_j' = -∇_{W_j} L^N`, where `L^N = ½ |Y - W_N ⋯ W_1 X|²`,
converges to a global minimizer of `L^N`. The proof does not use the assumption on the rank. -/
theorem conjecture_41a (hN : 2 < N) (hd : ∀ i ≤ N, 1 ≤ d i) (X : Matrix (Fin (d 0)) (Fin p) ℝ)
    (Y : Matrix (Fin (d N)) (Fin p) ℝ) (_hX : (X * Xᵀ).rank = d 0) :
    ∀ᵐ W₀ ∂(volume : Measure (Point (nPar d N))), ∃ x, IsFlowLine (loss X Y) univ x ∧ x 0 = W₀ ∧
      ∃ Ws, Tendsto x atTop (𝓝 Ws) ∧ IsGlobalMin X Y Ws :=
  exists_flow_to_globalMin_ae hN.le hd X Y

/-- With `X = 1` the loss is `½ |W_N ⋯ W_1 - Y|²`. -/
theorem loss_one (Y : Matrix (Fin (d N)) (Fin (d 0)) ℝ) (W : Point (nPar d N)) :
    loss 1 Y W = 1 / 2 * ip (seg (fac W) 0 N - Y) (seg (fac W) 0 N - Y) := by
  rw [loss, pre_one]

/-- **The overfitting conjecture of Chitour, Liao and Couillet** (Conjecture 1 in arXiv:1811.03568v3), with `N = H + 1`.
Their system is the gradient flow of `L(W) = ½ |Σ_Y - W_{H+1} ⋯ W_1|²` (see `loss_one`), where `Σ_Y = [S_Y 0]` and
`S_Y` is diagonal. For almost every initial condition the trajectory converges to a global minimum of `L`. They assume that
the diagonal entries `s 0, s 1, …` are positive and distinct, and that `d N ≤ d i` for all `i`. None of this is needed. -/
theorem overfitting_conjecture (hN : 2 ≤ N) (hd : ∀ i ≤ N, 1 ≤ d i) (s : ℕ → ℝ) :
    ∀ᵐ W₀ ∂(volume : Measure (Point (nPar d N))), ∃ x,
      IsFlowLine (loss (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) (rdiag (d N) (d 0) s)) univ x ∧ x 0 = W₀ ∧
        ∃ Ws, Tendsto x atTop (𝓝 Ws) ∧
          IsGlobalMin (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) (rdiag (d N) (d 0) s) Ws :=
  exists_flow_to_globalMin_ae hN hd 1 _


end LinearFlow
