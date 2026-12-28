module

public import LinearFlow.TheoremB
public import LinearFlow.Semialg.Growth
public import LinearFlow.Network.Loss

/-!
# Theorem B for analytic functions, and for polynomials

`comparison_theorem` asks for an o-minimal structure in which `F` is definable on balls and for the
Łojasiewicz inequality at the critical points of `F`. In a polynomially bounded structure the
inequality is a theorem (`lojasiewicz_of_polyBounded`). So for a general analytic function only one
classical fact is needed, `AnalyticTameness`. For semialgebraic functions, in particular for
polynomials, nothing is assumed.
-/

@[expose] public section


open Set Filter Topology WithLp
open DefinableGradient
open scoped ENNReal

noncomputable section
namespace LinearFlow

variable {n : ℕ}

/-- **The classical input for general analytic functions.** Some polynomially bounded o-minimal structure
contains every restriction of a real analytic function on an open set to a ball with closure in this
set. The structure of globally subanalytic sets has this property (Gabrielov; van den Dries; van den
Dries and Miller). This proposition is not proved here. It is used only in `theoremB`. -/
def AnalyticTameness : Prop :=
  ∃ S : OMinimal, PolyBounded S ∧ ∀ (n : ℕ) (O : Set (Point n)) (F : Point n → ℝ),
    IsOpen O → AnalyticOnNhd ℝ F O → DefinableOnBalls S F O

/-- Theorem B in a polynomially bounded o-minimal structure. -/
theorem theoremB_polyBounded {S : OMinimal} (hS : PolyBounded S) {O : Set (Point n)} (hO : IsOpen O)
    {F : Point n → ℝ} (hF : AnalyticOnNhd ℝ F O) (hdef : DefinableOnBalls S F O) (𝓗 : Set (LocalFun O))
    (h𝓗 : 𝓗.Countable) (k ℓ : ℕ) :
    ((startSet F O 𝓗 k ℓ).Nonempty → k + ℓ ≤ n) ∧
      dimP (startSet F O 𝓗 k ℓ) ≤ ((n - k - ℓ : ℕ) : ℝ≥0∞) ∧
      dimH (startSet F O 𝓗 k ℓ) ≤ ((n - k - ℓ : ℕ) : ℝ≥0∞) :=
  comparison_theorem S hO hF hdef (fun _ hy _ => lojasiewicz_of_polyBounded hS hO hF hdef hy) 𝓗 h𝓗 k ℓ

/-- **Theorem B**, for every real analytic function on an open subset of `ℝⁿ`, as in the paper. The only
hypothesis besides the data is the classical fact `AnalyticTameness`. -/
theorem theoremB (hcl : AnalyticTameness) {O : Set (Point n)} (hO : IsOpen O) {F : Point n → ℝ}
    (hF : AnalyticOnNhd ℝ F O) (𝓗 : Set (LocalFun O)) (h𝓗 : 𝓗.Countable) (k ℓ : ℕ) :
    ((startSet F O 𝓗 k ℓ).Nonempty → k + ℓ ≤ n) ∧
      dimP (startSet F O 𝓗 k ℓ) ≤ ((n - k - ℓ : ℕ) : ℝ≥0∞) ∧
      dimH (startSet F O 𝓗 k ℓ) ≤ ((n - k - ℓ : ℕ) : ℝ≥0∞) := by
  obtain ⟨S, hS, hdef⟩ := hcl
  exact theoremB_polyBounded hS hO hF (hdef n O F hO hF) 𝓗 h𝓗 k ℓ

theorem PolyClosed.eval {P : (Point n → ℝ) → Prop} (hP : PolyClosed P) (p : MvPolynomial (Fin n) ℝ) :
    P fun x => MvPolynomial.eval x.ofLp p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hP.const a
  | add p q hp hq => simpa using hP.add hp hq
  | mul_X p i hp => simpa using hP.mul hp (hP.coord i)

/-- **Theorem B for polynomials**, without any hypothesis besides the data. -/
theorem theoremB_polynomial (p : MvPolynomial (Fin n) ℝ) (𝓗 : Set (LocalFun (univ : Set (Point n))))
    (h𝓗 : 𝓗.Countable) (k ℓ : ℕ) :
    ((startSet (fun x => MvPolynomial.eval x.ofLp p) univ 𝓗 k ℓ).Nonempty → k + ℓ ≤ n) ∧
      dimP (startSet (fun x => MvPolynomial.eval x.ofLp p) univ 𝓗 k ℓ) ≤ ((n - k - ℓ : ℕ) : ℝ≥0∞) ∧
      dimH (startSet (fun x => MvPolynomial.eval x.ofLp p) univ 𝓗 k ℓ) ≤ ((n - k - ℓ : ℕ) : ℝ≥0∞) := by
  refine theoremB_polyBounded semialgebraic_polyBounded isOpen_univ ((polyClosed_analytic univ).eval p)
    (fun y r _ => ?_) 𝓗 h𝓗 k ℓ
  have h1 : DefP semialgebraic fun x : Point n => ‖x - y‖ < r :=
    DefP.lt (Dfn.norm (Dfn.vsub Dfn.id (Dfn.const y))) (Dfn.const r)
  have h2 : DefP semialgebraic fun x : Point n => x ∈ Metric.ball y r :=
    h1.congr fun x => by rw [Metric.mem_ball, dist_eq_norm]
  exact Dfn.defScalar ((polyClosed_dfn semialgebraic).eval p) h2


end LinearFlow
