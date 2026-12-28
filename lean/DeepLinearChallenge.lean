module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.OuterMeasure.OfFunction
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Global convergence of deep linear gradient flow

This file states the main results of the paper *Almost-everywhere global convergence of deep linear gradient
flow with arbitrary data* by Luqman Osman. It imports Mathlib only. The proofs are in the library `LinearFlow`.

**Setting.** Fix a depth `N ≥ 2`, widths `d 0, …, d N ≥ 1`, and real matrices `X` (size `d 0 × p`) and `Y` (size
`d N × p`). The parameters are the matrices `W₁, …, W_N`, where `W_{i+1}` has size `d (i+1) × d i`. The loss is
`F(W) = ½ ‖W_N ⋯ W₁ X - Y‖²`, half the sum of the squared entries. Gradient flow is `W' = -∇F(W)`, with the gradient taken
in the entries of the factors.

**Results.**

* `theoremA`: every trajectory exists for all `t ≥ 0`, is unique, and converges to a critical point. The starting
  points whose limit is not a global minimizer form a set of packing and Hausdorff dimension at most `n - 1`, where `n`
  is the number of parameters. Among them, the starting points along which the largest eigenvalue of `-(1+t) D²F` tends to
  `0` form a set of dimension at most `n - 2`.
* `conjecture_41a`: Conjecture 41(a) of Bah, Rauhut, Terstiege and Westdickenberg.
* `overfitting_conjecture`: Conjecture 1 of Chitour, Liao and Couillet, the overfitting conjecture.

In both conjectures "almost every" refers to Lebesgue measure on the space of all entries. No rank, size or genericity
assumption on the data is needed.

**Conventions.** Layers are counted from `0`, so the matrix `W_{i+1}` of the paper is `fac W i`. All parameters
are collected in one vector of `ℝⁿ`, whose coordinates are the matrix entries in some fixed order. The Euclidean inner
product of two such vectors is the sum of the products of the entries, so `gradient` is the gradient in the entries.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace DefinableGradient

/-- The Euclidean space `ℝᵈ`. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

end DefinableGradient

namespace LinearFlow

open DefinableGradient

variable {d : ℕ → ℕ} {N p n : ℕ}

/-! ## The network and its loss -/

/-- A sequence of matrices with matching sizes. Only the first `N` of them are used. -/
abbrev Chain (d : ℕ → ℕ) : Type := ∀ i : ℕ, Matrix (Fin (d (i + 1))) (Fin (d i)) ℝ

/-- The identity pattern between two index ranges. It is the identity matrix if `a = b`. -/
def idPat (a b : ℕ) : Matrix (Fin a) (Fin b) ℝ := Matrix.of fun i j => if i.val = j.val then 1 else 0

/-- The product `A (l-1) ⋯ A k`, for `k ≤ l`. -/
def seg (A : Chain d) (k : ℕ) : (l : ℕ) → Matrix (Fin (d l)) (Fin (d k)) ℝ
  | 0 => idPat _ _
  | l + 1 => if k = l + 1 then idPat _ _ else A l * seg A k l

/-- `A (i-1) ⋯ A 0 X`. -/
def pre (X : Matrix (Fin (d 0)) (Fin p) ℝ) (A : Chain d) (i : ℕ) : Matrix (Fin (d i)) (Fin p) ℝ :=
  seg A 0 i * X

section
variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

/-- `⟨A, B⟩ = tr(Aᵀ B)`. -/
def ip (A B : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

end

/-- The positions of the entries of the factors. -/
abbrev Idx (d : ℕ → ℕ) (N : ℕ) : Type := Σ i : Fin N, Fin (d (i + 1)) × Fin (d i)

/-- The number of parameters. -/
def nPar (d : ℕ → ℕ) (N : ℕ) : ℕ := Fintype.card (Idx d N)

/-- A numbering of the entries. -/
def idxEquiv (d : ℕ → ℕ) (N : ℕ) : Idx d N ≃ Fin (nPar d N) := Fintype.equivFin _

/-- The factors that belong to a parameter vector. -/
def fac (W : Point (nPar d N)) : Chain d := fun i =>
  if h : i < N then Matrix.of fun a b => W (idxEquiv d N ⟨⟨i, h⟩, a, b⟩) else 0

/-- **The loss** `F(W) = ½ |W_N ⋯ W_1 X - Y|²`, equation (1.1). -/
def loss (X : Matrix (Fin (d 0)) (Fin p) ℝ) (Y : Matrix (Fin (d N)) (Fin p) ℝ)
    (W : Point (nPar d N)) : ℝ :=
  1 / 2 * ip (pre X (fac W) N - Y) (pre X (fac W) N - Y)

/-- `W` minimizes the loss. -/
def IsGlobalMin (X : Matrix (Fin (d 0)) (Fin p) ℝ) {N : ℕ} (Y : Matrix (Fin (d N)) (Fin p) ℝ)
    (W : Point (nPar d N)) : Prop := ∀ W', loss X Y W ≤ loss X Y W'

/-- The rectangular diagonal matrix `M_⊥` with diagonal entries `s j`. -/
def rdiag (a b : ℕ) (s : ℕ → ℝ) : Matrix (Fin a) (Fin b) ℝ := Matrix.of fun i j => if i.val = j.val then s j.val else 0

/-! ## Gradient flow -/

/-- A solution of `x' = -∇F(x)` on `[0,∞)` with values in `O`, equation (2.1). -/
structure IsFlowLine (F : Point n → ℝ) (O : Set (Point n)) (x : ℝ → Point n) : Prop where
  mem : ∀ t, 0 ≤ t → x t ∈ O
  deriv : ∀ t, 0 ≤ t → HasDerivWithinAt x (-gradient F (x t)) (Ici 0) t

/-- `-(1+t) D²F(x(t))`, the matrix whose ordered eigenvalues enter Theorem B. The second
derivative is the derivative of the gradient. -/
def scaledHessian (F : Point n → ℝ) (x : ℝ → Point n) (t : ℝ) : Point n →L[ℝ] Point n :=
  -((1 + t) • fderiv ℝ (gradient F) (x t))

/-- The largest eigenvalue of `-(1+t) D²F(x(t))`. -/
def topEig (F : Point n → ℝ) (x : ℝ → Point n) (t : ℝ) : ℝ :=
  sSup {μ : ℝ | ∃ v : Point n, v ≠ 0 ∧ scaledHessian F x t v = μ • v}

/-- A trajectory of the gradient flow of the loss whose limit is not a global minimizer. -/
def IsNonglobal (X : Matrix (Fin (d 0)) (Fin p) ℝ) (Y : Matrix (Fin (d N)) (Fin p) ℝ)
    (x : ℝ → Point (nPar d N)) : Prop :=
  IsFlowLine (loss X Y) univ x ∧ ∃ Ws, Tendsto x atTop (𝓝 Ws) ∧ ¬ IsGlobalMin X Y Ws

/-- The initial tuples whose trajectory converges to a point that is not a global minimizer. -/
def nonglobalSet (X : Matrix (Fin (d 0)) (Fin p) ℝ) (Y : Matrix (Fin (d N)) (Fin p) ℝ) :
    Set (Point (nPar d N)) := {W₀ | ∃ x, IsNonglobal X Y x ∧ x 0 = W₀}

/-- The initial tuples for which, in addition, the largest eigenvalue of `-(1+t) D²F(W(t))` tends
to `0`. -/
def flatSet (X : Matrix (Fin (d 0)) (Fin p) ℝ) (Y : Matrix (Fin (d N)) (Fin p) ℝ) :
    Set (Point (nPar d N)) :=
  {W₀ | ∃ x, (IsNonglobal X Y x ∧ Tendsto (topEig (loss X Y) x) atTop (𝓝 0)) ∧ x 0 = W₀}

/-! ## Packing dimension

Mathlib has Hausdorff dimension but no packing dimension. This is the standard definition (Falconer, *Fractal
Geometry*, Section 3.4). -/

section
variable {X : Type*} [MetricSpace X]

/-- A finite family of pairwise disjoint closed balls with centers in `E` and radii in `(0,δ]`,
given as pairs (center, radius). -/
structure IsPacking (E : Set X) (δ : ℝ) (B : Finset (X × ℝ)) : Prop where
  center : ∀ b ∈ B, b.1 ∈ E
  pos : ∀ b ∈ B, 0 < b.2
  le : ∀ b ∈ B, b.2 ≤ δ
  disjoint : (B : Set (X × ℝ)).PairwiseDisjoint fun b => Metric.closedBall b.1 b.2

/-- `P^s_δ(E)`. -/
def packPre (s δ : ℝ) (E : Set X) : ℝ≥0∞ :=
  ⨆ (B : Finset (X × ℝ)) (_ : IsPacking E δ B), ∑ b ∈ B, ENNReal.ofReal ((2 * b.2) ^ s)

/-- `P^s_0(E) = lim_{δ → 0} P^s_δ(E)`. -/
def packPre0 (s : ℝ) (E : Set X) : ℝ≥0∞ := ⨅ (δ : ℝ) (_ : 0 < δ), packPre s δ E

/-- The empty set has packing premeasure zero. The next definition needs this. -/
theorem packPre0_empty (s : ℝ) : packPre0 s (∅ : Set X) = 0 := by
  sorry

/-- The packing measure `P^s`: the infimum of `∑ P^s_0(E_i)` over countable covers. -/
def packMeas (s : ℝ) : OuterMeasure X := OuterMeasure.ofFunction (packPre0 s) (packPre0_empty s)

/-- Packing dimension: the critical exponent of the packing measures. -/
def dimP (E : Set X) : ℝ≥0∞ := ⨅ (s : ℝ≥0) (_ : packMeas (s : ℝ) E = 0), (s : ℝ≥0∞)

end

/-! ## The main results -/

/-- **Theorem A.** Let `N ≥ 2` and let all widths be at least one. The data `X`, `Y` are arbitrary.

(a) For every starting point `W₀` the gradient flow of the loss has a solution on `[0,∞)`. It is unique, and it
converges to a critical point.

(b) The starting points whose limit is not a global minimizer form a set of packing and Hausdorff dimension at most
`n - 1`. Along each such trajectory the largest eigenvalue of `-(1+t) D²F` has a limit in `[0,∞]`. The starting points for
which this limit is `0` form a set of packing and Hausdorff dimension at most `n - 2`. -/
theorem theoremA (hN : 2 ≤ N) (hd : ∀ i ≤ N, 1 ≤ d i)
    (X : Matrix (Fin (d 0)) (Fin p) ℝ) (Y : Matrix (Fin (d N)) (Fin p) ℝ) :
    -- (a) existence, uniqueness and convergence
    (∀ W₀ : Point (nPar d N), ∃ x, IsFlowLine (loss X Y) univ x ∧ x 0 = W₀ ∧
      (∀ x', IsFlowLine (loss X Y) univ x' → x' 0 = W₀ → ∀ t, 0 ≤ t → x' t = x t) ∧
      ∃ Ws, Tendsto x atTop (𝓝 Ws) ∧ gradient (loss X Y) Ws = 0) ∧
    -- (b) the initial tuples with a limit that is not a global minimizer
    (dimP (nonglobalSet X Y) ≤ ((nPar d N - 1 : ℕ) : ℝ≥0∞) ∧
      dimH (nonglobalSet X Y) ≤ ((nPar d N - 1 : ℕ) : ℝ≥0∞)) ∧
    (∀ x, IsNonglobal X Y x → ∃ l : EReal, 0 ≤ l ∧
      Tendsto (fun t => (topEig (loss X Y) x t : EReal)) atTop (𝓝 l)) ∧
    (dimP (flatSet X Y) ≤ ((nPar d N - 2 : ℕ) : ℝ≥0∞) ∧
      dimH (flatSet X Y) ≤ ((nPar d N - 2 : ℕ) : ℝ≥0∞)) := by
  sorry

/-- **Conjecture 41(a) of Bah, Rauhut, Terstiege and Westdickenberg** (arXiv:1910.05505v5). If `X Xᵀ` has full rank and
`N > 2`, then for almost all initial values the flow `W_j' = -∇_{W_j} L^N`, where `L^N = ½ |Y - W_N ⋯ W_1 X|²`,
converges to a global minimizer of `L^N`. The proof does not use the assumption on the rank. -/
theorem conjecture_41a (hN : 2 < N) (hd : ∀ i ≤ N, 1 ≤ d i) (X : Matrix (Fin (d 0)) (Fin p) ℝ)
    (Y : Matrix (Fin (d N)) (Fin p) ℝ) (_hX : (X * X.transpose).rank = d 0) :
    ∀ᵐ W₀ ∂(volume : Measure (Point (nPar d N))), ∃ x, IsFlowLine (loss X Y) univ x ∧ x 0 = W₀ ∧
      ∃ Ws, Tendsto x atTop (𝓝 Ws) ∧ IsGlobalMin X Y Ws := by
  sorry

/-- **The overfitting conjecture of Chitour, Liao and Couillet** (Conjecture 1 in arXiv:1811.03568v3), with `N = H + 1`.
After a change of coordinates their system is the gradient flow of `L(W) = ½ |Σ_Y - W_{H+1} ⋯ W_1|²`, where `Σ_Y = [S_Y 0]`
and `S_Y` is diagonal. This is `loss 1 Σ_Y`. For almost every initial condition the trajectory converges to a global minimum
of `L`. They assume that the diagonal entries `s 0, s 1, …` are positive and distinct, and that `d N ≤ d i` for all `i`.
None of this is needed. -/
theorem overfitting_conjecture (hN : 2 ≤ N) (hd : ∀ i ≤ N, 1 ≤ d i) (s : ℕ → ℝ) :
    ∀ᵐ W₀ ∂(volume : Measure (Point (nPar d N))), ∃ x,
      IsFlowLine (loss (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) (rdiag (d N) (d 0) s)) univ x ∧ x 0 = W₀ ∧
        ∃ Ws, Tendsto x atTop (𝓝 Ws) ∧
          IsGlobalMin (1 : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) (rdiag (d N) (d 0) s) Ws := by
  sorry

end LinearFlow
