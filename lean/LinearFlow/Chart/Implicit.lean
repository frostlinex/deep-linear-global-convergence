module

public import LinearFlow.Chart.Submersion
public import LinearFlow.Network.Smooth
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Data.Matrix.Block

/-!
# The analytic implicit function theorem, and matrices with analytic entries
-/

@[expose] public section


open Matrix Set Filter Topology
open scoped ContDiff

noncomputable section
namespace LinearFlow

/-- The analytic implicit function theorem at a zero of `H` with invertible partial derivative. -/
theorem exists_implicit {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H : E₁ × E₂ → E₂} {x₀ : E₁}
    (hH : AnalyticAt ℝ H (x₀, 0)) (h0 : H (x₀, 0) = 0) (hinj : ∀ v, fderiv ℝ H (x₀, 0) (0, v) = 0 → v = 0) :
    ∃ τ : E₁ → E₂, AnalyticAt ℝ τ x₀ ∧ τ x₀ = 0 ∧ (∀ᶠ x in 𝓝 x₀, H (x, τ x) = 0) ∧
      ∀ w, fderiv ℝ H (x₀, 0) (w, 0) = 0 → fderiv ℝ τ x₀ w = 0 := by
  have : CompleteSpace E₁ := FiniteDimensional.completeSpace ℝ E₁
  have : CompleteSpace E₂ := FiniteDimensional.completeSpace ℝ E₂
  have hc : ContDiffAt ℝ ω H (x₀, 0) := hH.contDiffAt
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  have hinv : (fderiv ℝ H (x₀, 0) ∘L .inr ℝ E₁ E₂).IsInvertible := by
    let L : E₂ →ₗ[ℝ] E₂ := (fderiv ℝ H (x₀, 0) ∘L .inr ℝ E₁ E₂ : E₂ →L[ℝ] E₂)
    have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => hinj v hv
    refine ⟨(LinearEquiv.ofInjectiveEndo L hL).toContinuousLinearEquiv, ?_⟩
    ext v; rfl
  refine ⟨hc.implicitFunction hω hinv, (hc.contDiffAt_implicitFunction hω hinv).analyticAt,
    hc.implicitFunction_apply_self hω hinv, ?_, fun w hw => ?_⟩
  · filter_upwards [hc.eventually_apply_implicitFunction hω hinv] with x hx
    rw [hx, h0]
  · rw [(hc.hasStrictFDerivAt_implicitFunction hω hinv).hasFDerivAt.fderiv]
    have h1 : (fderiv ℝ H (x₀, 0) ∘L .inl ℝ E₁ E₂) w = 0 := hw
    show (-(fderiv ℝ H (x₀, 0) ∘L .inr ℝ E₁ E₂).inverse) ((fderiv ℝ H (x₀, 0) ∘L .inl ℝ E₁ E₂) w) = 0
    rw [h1, map_zero]

/-! ### Matrices with analytic entries -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {a b c e : Type*}

/-- All entries are analytic at the point. -/
def AMat (M : E → Matrix a b ℝ) (x : E) : Prop := ∀ i j, AnalyticAt ℝ (fun z => M z i j) x

namespace AMat

theorem const (M : Matrix a b ℝ) : AMat (fun _ : E => M) x := fun _ _ => analyticAt_const

theorem mul [Fintype b] {M : E → Matrix a b ℝ} {R : E → Matrix b c ℝ} (hM : AMat M x) (hR : AMat R x) :
    AMat (fun z => M z * R z) x := fun i j => by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hM i k).mul (hR k j)

theorem add {M R : E → Matrix a b ℝ} (hM : AMat M x) (hR : AMat R x) : AMat (fun z => M z + R z) x :=
  fun i j => (hM i j).add (hR i j)

theorem sub {M R : E → Matrix a b ℝ} (hM : AMat M x) (hR : AMat R x) : AMat (fun z => M z - R z) x :=
  fun i j => (hM i j).sub (hR i j)

theorem neg {M : E → Matrix a b ℝ} (hM : AMat M x) : AMat (fun z => -M z) x := fun i j => (hM i j).neg

theorem transpose {M : E → Matrix a b ℝ} (hM : AMat M x) : AMat (fun z => (M z)ᵀ) x := fun i j => hM j i

theorem submatrix {M : E → Matrix a b ℝ} (hM : AMat M x) (f : c → a) (g : e → b) :
    AMat (fun z => (M z).submatrix f g) x := fun i j => hM (f i) (g j)

theorem fromBlocks {A : E → Matrix a b ℝ} {B : E → Matrix a c ℝ} {C : E → Matrix e b ℝ} {D : E → Matrix e c ℝ}
    (hA : AMat A x) (hB : AMat B x) (hC : AMat C x) (hD : AMat D x) :
    AMat (fun z => Matrix.fromBlocks (A z) (B z) (C z) (D z)) x := by
  rintro (i | i) (j | j)
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j

theorem det [Fintype a] [DecidableEq a] {M : E → Matrix a a ℝ} (hM : AMat M x) :
    AnalyticAt ℝ (fun z => (M z).det) x := by
  simp only [Matrix.det_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  have h1 : AnalyticAt ℝ (fun z => ∏ i, M z (σ i) i) x :=
    Finset.analyticAt_fun_prod _ fun i _ => hM (σ i) i
  have h2 : (fun z => Equiv.Perm.sign σ • ∏ i, M z (σ i) i) =
      fun z => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M z (σ i) i := by
    funext z; rw [Units.smul_def, zsmul_eq_mul]
  rw [h2]; exact analyticAt_const.mul h1

theorem inv [Fintype a] [DecidableEq a] {M : E → Matrix a a ℝ} (hM : AMat M x) (hdet : (M x).det ≠ 0) :
    AMat (fun z => (M z)⁻¹) x := by
  intro i j
  have h1 : (fun z => (M z)⁻¹ i j) = fun z => (M z).det⁻¹ * (M z).adjugate i j := by
    funext z; rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [h1]
  refine (hM.det.inv hdet).mul ?_
  simp only [Matrix.adjugate_apply]
  refine AMat.det fun k l => ?_
  by_cases hk : k = j
  · subst hk; simp only [Matrix.updateRow_self]; exact analyticAt_const
  · simp only [Matrix.updateRow_ne hk]; exact hM k l

theorem comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → E} {y : F} {M : E → Matrix a b ℝ}
    (hM : AMat M (f y)) (hf : AnalyticAt ℝ f y) : AMat (fun z => M (f z)) y := fun i j =>
  AnalyticAt.comp (g := fun z => M z i j) (hM i j) hf

theorem ip [Fintype a] [Fintype b] {M R : E → Matrix a b ℝ} (hM : AMat M x) (hR : AMat R x) :
    AnalyticAt ℝ (fun z => LinearFlow.ip (M z) (R z)) x := by
  simp only [LinearFlow.ip]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => (hM i j).mul (hR i j)

end AMat

/-- Polynomial matrices of the parameters have analytic entries. -/
theorem polyClosed_analyticAt {n : ℕ} (W : DefinableGradient.Point n) :
    PolyClosed fun f : DefinableGradient.Point n → ℝ => AnalyticAt ℝ f W where
  const _ := analyticAt_const
  coord k := (EuclideanSpace.proj k : DefinableGradient.Point n →L[ℝ] ℝ).analyticAt W
  add hf hg := hf.add hg
  mul hf hg := hf.mul hg

end LinearFlow
