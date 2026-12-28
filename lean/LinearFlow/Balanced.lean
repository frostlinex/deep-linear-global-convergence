module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Matrix

/-!
# Conjecture 41(b) and (c) of Bah et al.: counterexamples

These are the machine-checked parts of Section 11 of the paper.

* `counterexample`: data and a balanced solution of the gradient flow that satisfies the hypotheses of Conjecture 41(b) of
  arXiv:1910.05505v5 for `N = 2` and `r = 2`, but whose product does not converge to the limit that the conjecture predicts.
* `all_negative`: for `N = 2` and all widths one, every negative initial product has rank one and flows to zero, against
  Conjecture 41(c). The equation `x' = 2|x|(1 - x)` is the flow of the product for balanced factors.

The other counterexamples in Section 11, for every depth and rank, are proved on paper only.
-/

@[expose] public section

noncomputable section
open Filter Topology Real Matrix
open scoped Matrix
namespace LinearFlow.Balanced
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def z (t : ℝ) : ℝ := (√(5*exp (8*t)-1))⁻¹
def dz (r : ℝ) : ℝ := -4*r*(1+r^2)

lemma z_zero : z 0 = 1/2 := by
  have a : √(4:ℝ) = 2 := (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [z, a]

lemma z_deriv {t : ℝ} (ht : 0 ≤ t) : HasDerivAt z (dz (z t)) t := by
  have he : 1 ≤ exp (8*t) := one_le_exp (by positivity)
  have hp : 0 < 5*exp (8*t)-1 := by linarith
  have hs : 0 < √(5*exp (8*t)-1) := sqrt_pos.mpr hp
  have hx : HasDerivAt (fun s : ℝ => 5*exp (8*s)-1)
      (5*(exp (8*t)*(8*1))) t :=
    ((((hasDerivAt_id' t).const_mul 8).exp).const_mul 5).sub_const 1
  apply ((hx.sqrt hp.ne').inv hs.ne').congr_deriv
  change -(5*(exp (8*t)*(8*1))/(2*√(5*exp (8*t)-1))) /
     (√(5*exp (8*t)-1))^2 = _
  unfold dz z
  field_simp
  nlinarith [Real.sq_sqrt hp.le]

abbrev M23 := Matrix (Fin 2) (Fin 3) ℝ
abbrev M32 := Matrix (Fin 3) (Fin 2) ℝ
abbrev M33 := Matrix (Fin 3) (Fin 3) ℝ

def X : M33 := !![2,0,0; 0,2,0; 0,0,1]
def target : M33 := !![1,0,0; 0,1,0; 0,0,0]

def L (r : ℝ) : M23 := !![3/5,4/5,0; r*(4/5),r*(-3/5),0]
def R (r : ℝ) : M32 := !![3/5,r*(-4/5); 4/5,r*(3/5); 0,0]

def DL (r : ℝ) : M23 := !![0,0,0; r*(4/5),r*(-3/5),0]
def DR (r : ℝ) : M32 := !![0,r*(-4/5); 0,r*(3/5); 0,0]

def resid (A : M23) (B : M32) := (B*A*X-X)*Xᵀ

def Flow (A : ℝ → M23) (B : ℝ → M32) : Prop :=
  ∀ t, 0 ≤ t →
    (∀ i j, HasDerivAt (fun s => A s i j)
      ((-(B t)ᵀ * resid (A t) (B t)) i j) t) ∧
    (∀ i j, HasDerivAt (fun s => B s i j)
      ((-resid (A t) (B t) * (A t)ᵀ) i j) t)

lemma formula (r : ℝ) : resid (L r) (R r) =
    !![-64/25*(1+r^2),48/25*(1+r^2),0;
        48/25*(1+r^2),-36/25*(1+r^2),0; 0,0,-1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [resid,L,R,X,mul_apply,Fin.sum_univ_two,Fin.sum_univ_three,Matrix.vecHead,Matrix.vecTail,Function.swap] <;> ring

lemma gradL (r : ℝ) : -(R r)ᵀ * resid (L r) (R r) = DL (dz r) := by
  rw [formula]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    norm_num [R,DL,dz,mul_apply,Fin.sum_univ_three,Matrix.vecHead,Matrix.vecTail,Function.swap] <;> ring

lemma gradR (r : ℝ) : -resid (L r) (R r) * (L r)ᵀ = DR (dz r) := by
  rw [formula]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [L,DR,dz,mul_apply,Fin.sum_univ_three,Matrix.vecHead,Matrix.vecTail,Function.swap] <;> ring

theorem solves : Flow (fun t => L (z t)) (fun t => R (z t)) := by
  intro t ht
  obtain hv := z_deriv ht
  constructor
  · intro i j
    rw [gradL]
    fin_cases i <;> fin_cases j
    · exact hasDerivAt_const t (3/5 : ℝ)
    · exact hasDerivAt_const t (4/5 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)
    · exact hv.mul_const (4/5)
    · exact hv.mul_const (-3/5)
    · exact hasDerivAt_const t (0 : ℝ)
  · intro i j
    rw [gradR]
    fin_cases i <;> fin_cases j
    · exact hasDerivAt_const t (3/5 : ℝ)
    · exact hv.mul_const (-4/5)
    · exact hasDerivAt_const t (4/5 : ℝ)
    · exact hv.mul_const (3/5)
    · exact hasDerivAt_const t (0 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)

def top (B : M33) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![B 0 0,B 0 1; B 1 0,B 1 1]

theorem suppress (r : ℝ) : (R r * L r) 0 0 ≤ 9/25 := by
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  norm_num [R,L]
  nlinarith [sq_nonneg r]

theorem blocked :
    ¬ Tendsto (fun t => R (z t) * L (z t)) atTop (𝓝 target) := by
  intro h
  have hc : Continuous (fun p : M33 => p 0 0) :=
    (continuous_id (X := M33)).matrix_elem 0 0
  have hv : Tendsto (fun t => (R (z t) * L (z t)) 0 0) atTop (𝓝 (target 0 0)) :=
    (hc.tendsto target).comp h
  have hb := le_of_tendsto hv (b := (9:ℝ)/25) (Eventually.of_forall fun t => suppress (z t))
  norm_num [target] at hb

theorem balanced (r : ℝ) : (R r)ᵀ * R r = L r * (L r)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [R,L] <;> ring

/-- A balanced autoencoder solution for all t≥0. The covariance is diagonal
with eigenvalues 4,4,1. The principal two columns are independent already
on the top minor, and both specified diagonal entries start positive. -/
theorem counterexample :
    X.det ≠ 0 ∧ X * Xᵀ = !![(4:ℝ),0,0; 0,4,0; 0,0,1] ∧
    ∃ (A : ℝ → M23) (B : ℝ → M32),
      Flow A B ∧ (∀ t, (B t)ᵀ * B t = A t * (A t)ᵀ) ∧
      (top (B 0 * A 0)).det = -(1/4 : ℝ) ∧
      0 < (B 0 * A 0) 0 0 ∧ 0 < (B 0 * A 0) 1 1 ∧
      ¬ Tendsto (fun t => B t * A t) atTop (𝓝 target) := by
  refine ⟨?_,?_,fun t => L (z t),fun t => R (z t),solves,
    fun t => balanced (z t),?_,?_,?_,blocked⟩
  · norm_num [X,det_fin_three]
  · ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      norm_num [X,Matrix.vecHead,Matrix.vecTail,Function.swap]
  all_goals norm_num [top,z_zero,det_fin_two,mul_apply,Fin.sum_univ_two,L,R]

def den (a t : ℝ) := (1-a⁻¹) * exp (2*t) - 1
def prod (a t : ℝ) := -(den a t)⁻¹

lemma den_pos {a t : ℝ} (ha : a < 0) (ht : 0 ≤ t) : 0 < den a t := by
  have c : 1 < 1-a⁻¹ := by linarith [inv_lt_zero.mpr ha]
  have h := one_le_exp (show (0:ℝ) ≤ 2*t by positivity)
  exact sub_pos.mpr (lt_of_lt_of_le c (le_mul_of_one_le_right (by linarith) h))

lemma at_zero {a : ℝ} (_ha : a < 0) : prod a 0 = a := by
  simp [prod,den]

lemma sign_neg {a t : ℝ} (ha : a < 0) (ht : 0 ≤ t) : prod a t < 0 :=
  neg_neg_of_pos (inv_pos.mpr (den_pos ha ht))

lemma curve {a t : ℝ} (ha : a < 0) (ht : 0 ≤ t) :
    HasDerivAt (prod a) (2*|prod a t| * (1-prod a t)) t := by
  have c : HasDerivAt (den a) ((1-a⁻¹)*(exp (2*t)*(2*1))) t :=
    ((((hasDerivAt_id' t).const_mul 2).exp).const_mul (1-a⁻¹)).sub_const 1
  have hd := (den_pos ha ht).ne'
  apply ((c.inv hd).neg).congr_deriv
  rw [abs_of_neg (sign_neg ha ht)]
  unfold prod
  field_simp
  unfold den
  ring

lemma zero_limit {a : ℝ} (ha : a < 0) :
    Tendsto (prod a) atTop (𝓝 0) := by
  have hh : (0:ℝ) < 1-a⁻¹ := by linarith [inv_lt_zero.mpr ha]
  have h₀ : Tendsto (fun t : ℝ => 2*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h₁ : Tendsto (fun t : ℝ => (1-a⁻¹)*exp (2*t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp h₀).const_mul_atTop hh
  have h₂ : Tendsto (den a) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (h₁.eventually (eventually_ge_atTop (b+1))).mono
      (fun x hx => le_sub_iff_add_le.mpr hx)
  have hneg := h₂.inv_tendsto_atTop.neg
  rw [neg_zero] at hneg
  exact hneg

/-- Every negative scalar start remains full rank for finite time and
converges to the rank-zero stratum under the balanced depth-two product flow. -/
theorem all_negative (a : ℝ) (ha : a < 0) :
    ∃ x : ℝ → ℝ, x 0 = a ∧
     (∀ t : ℝ, 0 ≤ t → x t < 0 ∧ HasDerivAt x (2*|x t| * (1-x t)) t) ∧
     Tendsto x atTop (𝓝 0) :=
  ⟨prod a,at_zero ha,fun _ ht => ⟨sign_neg ha ht,curve ha ht⟩,zero_limit ha⟩

end LinearFlow.Balanced
