module

public import LinearFlow.Defs
public import LinearFlow.Flow.Spectral
public import LinearFlow.Flow.Decay
public import LinearFlow.Def.Paths
public import LinearFlow.Packing.Dimension

/-!
# Definitions for the statement of Theorem B

Everything here follows Section 2 of the paper. `F` is real analytic on an open set `O ⊆ ℝⁿ`
and `x` is a solution of `x' = -∇F(x)` on `[0,∞)`.
-/

@[expose] public section


open Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace LinearFlow

variable {n : ℕ}

/-- The `a`-th ordered eigenvalue of `-(1+t) D²F(x(t))`; `λ₁ ≥ … ≥ λ_n`. -/
def lam (F : Point n → ℝ) (x : ℝ → Point n) (a : Fin n) (t : ℝ) : ℝ := ordEig (scaledHessian F x t) a

/-- `k₊`: the number of ordered eigenvalues with a limit in `(0,∞]`. -/
def kPlus (F : Point n → ℝ) (x : ℝ → Point n) : ℕ :=
  Set.ncard {a : Fin n | ∃ L : EReal, 0 < L ∧ Tendsto (fun t => (lam F x a t : EReal)) atTop (𝓝 L)}

/-- The indices of the eigenvalues with limit `0`. -/
def zeroIdx (F : Point n → ℝ) (x : ℝ → Point n) : Set (Fin n) :=
  {a | Tendsto (lam F x a) atTop (𝓝 0)}

/-- The span at time `t` of the eigenvectors that belong to the eigenvalues with limit `0`. -/
def zeroSpan (F : Point n → ℝ) (x : ℝ → Point n) (t : ℝ) : Submodule ℝ (Point n) :=
  Submodule.span ℝ {v | ∃ a ∈ zeroIdx F x, scaledHessian F x t v = lam F x a t • v}

/-- The neutral subspace `𝒩`: the limit of `zeroSpan F x t` as `t → ∞`, that is, the set of
limits of convergent vectors `w(t)` with `w(t) ∈ zeroSpan F x t` for large `t`. -/
def neutralSubspace (F : Point n → ℝ) (x : ℝ → Point n) : Submodule ℝ (Point n) where
  carrier := {v | ∃ w : ℝ → Point n, (∀ᶠ t in atTop, w t ∈ zeroSpan F x t) ∧ Tendsto w atTop (𝓝 v)}
  add_mem' := by
    rintro v v' ⟨w, hw, hl⟩ ⟨w', hw', hl'⟩
    exact ⟨fun t => w t + w' t, by
      filter_upwards [hw, hw'] with t h h' using Submodule.add_mem _ h h', hl.add hl'⟩
  zero_mem' := ⟨fun _ => 0, Eventually.of_forall fun _ => Submodule.zero_mem _, tendsto_const_nhds⟩
  smul_mem' := by
    rintro r v ⟨w, hw, hl⟩
    exact ⟨fun t => r • w t, by filter_upwards [hw] with t h using Submodule.smul_mem _ r h,
      hl.const_smul r⟩

/-- A real-valued `C¹` function on an open subset of `O`. -/
structure LocalFun (O : Set (Point n)) where
  dom : Set (Point n)
  isOpen_dom : IsOpen dom
  dom_subset : dom ⊆ O
  toFun : Point n → ℝ
  contDiffOn : ContDiffOn ℝ 1 toFun dom

/-- Condition (ii) of Theorem B at the limit point `xs` with neutral subspace `N`: `ℓ` functions
of the family vanish at `xs`, and their differentials are linearly independent on `N`. -/
def EndpointCondition {O : Set (Point n)} (𝓗 : Set (LocalFun O)) (ℓ : ℕ) (xs : Point n)
    (N : Submodule ℝ (Point n)) : Prop :=
  ∃ h : Fin ℓ → LocalFun O, (∀ i, h i ∈ 𝓗) ∧ (∀ i, xs ∈ (h i).dom ∧ (h i).toFun xs = 0) ∧
    LinearIndependent ℝ fun i =>
      ((fderiv ℝ (h i).toFun xs : Point n →L[ℝ] ℝ) : Point n →ₗ[ℝ] ℝ).domRestrict N

/-- The solutions considered in Theorem B. -/
structure IsCompared (F : Point n → ℝ) (O : Set (Point n)) (𝓗 : Set (LocalFun O)) (k ℓ : ℕ)
    (x : ℝ → Point n) : Prop where
  flow : IsFlowLine F O x
  limit : ∃ xs ∈ O, Tendsto x atTop (𝓝 xs) ∧ EndpointCondition 𝓗 ℓ xs (neutralSubspace F x)
  count : kPlus F x = k

/-- The set of initial points `x(0)` of the solutions in Theorem B. -/
def startSet (F : Point n → ℝ) (O : Set (Point n)) (𝓗 : Set (LocalFun O)) (k ℓ : ℕ) :
    Set (Point n) := {y | ∃ x, IsCompared F O 𝓗 k ℓ x ∧ x 0 = y}

/-- `F` is definable in `S` on every open ball with closure in `O`. For the structure of
globally subanalytic sets this holds for every real analytic `F`. -/
def DefinableOnBalls (S : OMinimal) (F : Point n → ℝ) (O : Set (Point n)) : Prop :=
  ∀ (y : Point n) (r : ℝ), Metric.closedBall y r ⊆ O → S.DefScalar (Metric.ball y r) F

end LinearFlow
