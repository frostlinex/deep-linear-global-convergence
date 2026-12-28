module

public import LinearFlow.Defs
public import LinearFlow.Network.Limit
public import LinearFlow.Statement

/-!
# The parameter space and the loss

The parameter space is `ℝⁿ` with `n = ∑ d (i+1) * d i`. The coordinates are the entries of the
factors `A 0, …, A (N-1)`, in some fixed order, so the Euclidean gradient is the gradient in the
entries of the factors. The loss is `½ |A (N-1) ⋯ A 0 X - Y|²`, equation (1.1) of the paper.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ} {N p : ℕ}

theorem nPar_eq (d : ℕ → ℕ) (N : ℕ) : nPar d N = ∑ i : Fin N, d (i + 1) * d i := by
  simp [nPar, Fintype.card_sigma]

/-- The parameter vector with given factors. -/
def vec (N : ℕ) (A : Chain d) : Point (nPar d N) := toLp 2 fun k =>
  A ((idxEquiv d N).symm k).1 ((idxEquiv d N).symm k).2.1 ((idxEquiv d N).symm k).2.2

theorem fac_apply (W : Point (nPar d N)) {i : ℕ} (h : i < N) (a : Fin (d (i + 1))) (b : Fin (d i)) :
    fac W i a b = W (idxEquiv d N ⟨⟨i, h⟩, a, b⟩) := by
  simp [fac, h]

theorem vec_apply (A : Chain d) {i : ℕ} (h : i < N) (a : Fin (d (i + 1))) (b : Fin (d i)) :
    vec N A (idxEquiv d N ⟨⟨i, h⟩, a, b⟩) = A i a b := by
  show A ((idxEquiv d N).symm (idxEquiv d N ⟨⟨i, h⟩, a, b⟩)).1
    ((idxEquiv d N).symm (idxEquiv d N ⟨⟨i, h⟩, a, b⟩)).2.1
    ((idxEquiv d N).symm (idxEquiv d N ⟨⟨i, h⟩, a, b⟩)).2.2 = _
  rw [Equiv.symm_apply_apply]

theorem fac_vec (A : Chain d) {i : ℕ} (h : i < N) : fac (vec N A) i = A i := by
  ext a b; rw [fac_apply _ h, vec_apply]

theorem ext_idx {W W' : Point (nPar d N)}
    (h : ∀ (i : ℕ) (hi : i < N) (a : Fin (d (i + 1))) (b : Fin (d i)),
      W (idxEquiv d N ⟨⟨i, hi⟩, a, b⟩) = W' (idxEquiv d N ⟨⟨i, hi⟩, a, b⟩)) : W = W' := by
  ext k
  obtain ⟨⟨⟨i, hi⟩, a, b⟩, rfl⟩ := (idxEquiv d N).surjective k
  exact h i hi a b

theorem vec_fac (W : Point (nPar d N)) : vec N (fac W) = W :=
  ext_idx fun i hi a b => by rw [vec_apply, fac_apply _ hi]

theorem fac_add_smul (W : Point (nPar d N)) (B : Chain d) (r : ℝ) {i : ℕ} (h : i < N) :
    fac (W + r • vec N B) i = (fac W + r • B) i := by
  ext a b
  rw [fac_apply _ h]
  simp only [PiLp.add_apply, PiLp.smul_apply, vec_apply, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, fac_apply W h]

theorem vec_add (A B : Chain d) : vec N (A + B) = vec N A + vec N B :=
  ext_idx fun i hi a b => by simp [vec_apply]

theorem vec_smul (r : ℝ) (A : Chain d) : vec N (r • A) = r • vec N A :=
  ext_idx fun i hi a b => by simp [vec_apply]

/-- The Euclidean inner product is the sum of the Frobenius inner products of the factors. -/
theorem inner_vec (A B : Chain d) : ⟪vec N A, vec N B⟫ = ∑ i : Fin N, ip (A i) (B i) := by
  rw [PiLp.inner_apply, ← (idxEquiv d N).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, ip]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 := vec_apply (N := N) A i.2 a b
  have h2 := vec_apply (N := N) B i.2 a b
  simp only [Fin.eta] at h1 h2
  rw [h1, h2]; simp [mul_comm]

theorem inner_vec_one (A : Chain d) {l : ℕ} (hl : l < N) (M : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) :
    ⟪vec N A, vec N (one l M)⟫ = ip (A l) M := by
  rw [inner_vec, Finset.sum_eq_single (⟨l, hl⟩ : Fin N)]
  · simp only [one_same]
  · intro i _ hi
    have : (i : ℕ) ≠ l := fun h => hi (Fin.ext h)
    rw [one_ne this, ip_zero_right]
  · simp

theorem norm_vec_one_sq {l : ℕ} (hl : l < N) (M : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) :
    ‖vec N (one l M)‖ ^ 2 = ip M M := by
  rw [← real_inner_self_eq_norm_sq, inner_vec_one _ hl, one_same]

theorem smul_one (r : ℝ) (l : ℕ) (M : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) :
    (r • one l M : Chain d) = one l (r • M) := by
  funext i
  by_cases h : i = l
  · subst h; simp
  · simp [one_ne h]

theorem one_add (l : ℕ) (M M' : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) :
    (one l (M + M') : Chain d) = one l M + one l M' := by
  funext i
  by_cases h : i = l
  · subst h; simp
  · simp [one_ne h]

variable {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d N)) (Fin p) ℝ}

/-! ### Polynomial functions of the parameters -/

/-- A class of functions that contains the polynomials. -/
structure PolyClosed {n : ℕ} (P : (Point n → ℝ) → Prop) : Prop where
  const : ∀ c : ℝ, P fun _ => c
  coord : ∀ k, P fun W => W k
  add : ∀ {f g}, P f → P g → P fun W => f W + g W
  mul : ∀ {f g}, P f → P g → P fun W => f W * g W

namespace PolyClosed
variable {n : ℕ} {P : (Point n → ℝ) → Prop}

theorem sum (hP : PolyClosed P) {ι : Type*} (s : Finset ι) {f : ι → Point n → ℝ}
    (h : ∀ i ∈ s, P (f i)) : P fun W => ∑ i ∈ s, f i W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hP.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact hP.add (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod (hP : PolyClosed P) {ι : Type*} (s : Finset ι) {f : ι → Point n → ℝ}
    (h : ∀ i ∈ s, P (f i)) : P fun W => ∏ i ∈ s, f i W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hP.const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact hP.mul (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- All entries of a matrix-valued function belong to the class. -/
def Mat {a b : Type*} (P : (Point n → ℝ) → Prop) (M : Point n → Matrix a b ℝ) : Prop :=
  ∀ i j, P fun W => M W i j

section
variable {a b c : Type*} {M : Point n → Matrix a b ℝ}

theorem mat_const (hP : PolyClosed P) {a b : Type*} (M : Matrix a b ℝ) : Mat P fun _ => M :=
  fun i j => hP.const (M i j)

theorem mat_mul [Fintype b] (hP : PolyClosed P) {M' : Point n → Matrix b c ℝ} (h : Mat P M) (h' : Mat P M') :
    Mat P fun W => M W * M' W := fun i j => by
  simp only [Matrix.mul_apply]
  exact hP.sum _ fun k _ => hP.mul (h i k) (h' k j)

theorem mat_add (hP : PolyClosed P) {M' : Point n → Matrix a b ℝ} (h : Mat P M) (h' : Mat P M') :
    Mat P fun W => M W + M' W := fun i j => hP.add (h i j) (h' i j)

theorem mat_smul (hP : PolyClosed P) {f : Point n → ℝ} (hf : P f) (h : Mat P M) :
    Mat P fun W => f W • M W := fun i j => hP.mul hf (h i j)

theorem mat_sub (hP : PolyClosed P) {M' : Point n → Matrix a b ℝ} (h : Mat P M) (h' : Mat P M') :
    Mat P fun W => M W - M' W := fun i j => by
  have := hP.add (h i j) (hP.mul (hP.const (-1)) (h' i j))
  simpa [sub_eq_add_neg] using this

theorem mat_transpose (h : Mat P M) : Mat P fun W => (M W)ᵀ := fun i j => h j i

theorem ip (hP : PolyClosed P) [Fintype a] [Fintype b] {M' : Point n → Matrix a b ℝ} (h : Mat P M) (h' : Mat P M') :
    P fun W => LinearFlow.ip (M W) (M' W) :=
  hP.sum _ fun i _ => hP.sum _ fun j _ => hP.mul (h i j) (h' i j)

theorem det (hP : PolyClosed P) [Fintype b] [DecidableEq b] {M : Point n → Matrix b b ℝ} (h : Mat P M) :
    P fun W => (M W).det := by
  simp only [Matrix.det_apply']
  exact hP.sum _ fun σ _ => hP.mul (hP.const _) (hP.prod _ fun i _ => h _ _)

end

theorem mat_fac {P : (Point (nPar d N) → ℝ) → Prop} (hP : PolyClosed P) (i : ℕ) :
    Mat P fun W => fac W i := fun a b => by
  by_cases h : i < N
  · simp only [fac_apply _ h]; exact hP.coord _
  · have : (fun W : Point (nPar d N) => fac W i a b) = fun _ => 0 := by
      funext W; simp [fac, h]
    rw [this]; exact hP.const 0

theorem mat_seg {P : (Point (nPar d N) → ℝ) → Prop} (hP : PolyClosed P) (k l : ℕ) :
    Mat P fun W => seg (fac W) k l := by
  induction l with
  | zero => exact hP.mat_const _
  | succ l ih =>
    by_cases h : k = l + 1
    · subst h; simp only [seg_self]; exact hP.mat_const _
    · simp only [seg, h, ite_false]; exact hP.mat_mul (hP.mat_fac l) ih

theorem mat_pre {P : (Point (nPar d N) → ℝ) → Prop} (hP : PolyClosed P) (i : ℕ) :
    Mat P fun W => pre X (fac W) i := hP.mat_mul (hP.mat_seg 0 i) (hP.mat_const X)

theorem mat_suf {P : (Point (nPar d N) → ℝ) → Prop} (hP : PolyClosed P) (i : ℕ) :
    Mat P fun W => suf N (fac W) i := hP.mat_seg i N

theorem loss {P : (Point (nPar d N) → ℝ) → Prop} (hP : PolyClosed P) : P (loss X Y) :=
  hP.mul (hP.const _) (hP.ip (hP.mat_sub (hP.mat_pre N) (hP.mat_const Y))
    (hP.mat_sub (hP.mat_pre N) (hP.mat_const Y)))

end PolyClosed

theorem polyClosed_analytic {n : ℕ} (s : Set (Point n)) :
    PolyClosed fun f : Point n → ℝ => AnalyticOnNhd ℝ f s where
  const _ := analyticOnNhd_const
  coord k := (EuclideanSpace.proj k : Point n →L[ℝ] ℝ).analyticOnNhd s
  add hf hg := fun x hx => (hf x hx).fun_add (hg x hx)
  mul hf hg := fun x hx => (hf x hx).fun_mul (hg x hx)

theorem polyClosed_dfn {n : ℕ} (S : OMinimal) : PolyClosed fun f : Point n → ℝ => Dfn S f where
  const c := Dfn.const c
  coord k := Dfn.coordinate Dfn.id k
  add hf hg := hf.add hg
  mul hf hg := hf.mul hg

theorem analytic_loss : AnalyticOnNhd ℝ (loss X Y) univ := (polyClosed_analytic univ).loss

/-- The loss is definable in every o-minimal structure. -/
theorem definable_loss (S : OMinimal) : DefinableOnBalls S (loss X Y) univ := fun y r _ => by
  have h1 : DefP S fun x : Point (nPar d N) => ‖x - y‖ < r :=
    DefP.lt (Dfn.norm (Dfn.vsub Dfn.id (Dfn.const y))) (Dfn.const r)
  have h2 : DefP S fun x : Point (nPar d N) => x ∈ Metric.ball y r :=
    h1.congr fun x => by rw [Metric.mem_ball, dist_eq_norm]
  exact Dfn.defScalar (polyClosed_dfn S).loss h2

/-! ### Derivatives along lines -/

/-- First and second derivative of a function that is a polynomial of degree at most `4` on a
line. -/
theorem deriv_of_quartic {n : ℕ} {F : Point n → ℝ} (hF : AnalyticOnNhd ℝ F univ) {W ξ : Point n}
    {c₀ c₁ c₂ c₃ c₄ : ℝ}
    (h : ∀ a : ℝ, F (W + a • ξ) = c₀ + a * c₁ + a ^ 2 * c₂ + a ^ 3 * c₃ + a ^ 4 * c₄) :
    ⟪gradient F W, ξ⟫ = c₁ ∧ ⟪fderiv ℝ (gradient F) W ξ, ξ⟫ = 2 * c₂ := by
  have hline : ∀ a : ℝ, HasDerivAt (fun a : ℝ => W + a • ξ) ξ a := fun a => by
    simpa using ((hasDerivAt_id a).smul_const ξ).const_add W
  have h1 : ∀ a : ℝ, fderiv ℝ F (W + a • ξ) ξ = c₁ + 2 * a * c₂ + 3 * a ^ 2 * c₃ + 4 * a ^ 3 * c₄ := by
    intro a
    have e1 : HasDerivAt (fun a : ℝ => F (W + a • ξ)) (fderiv ℝ F (W + a • ξ) ξ) a :=
      ((hF _ (mem_univ _)).differentiableAt.hasFDerivAt).comp_hasDerivAt a (hline a)
    have e2 : HasDerivAt (fun a : ℝ => c₀ + a * c₁ + a ^ 2 * c₂ + a ^ 3 * c₃ + a ^ 4 * c₄)
        (c₁ + 2 * a * c₂ + 3 * a ^ 2 * c₃ + 4 * a ^ 3 * c₄) a := by
      have := (((((hasDerivAt_id a).mul_const c₁).const_add c₀).add
        ((hasDerivAt_pow 2 a).mul_const c₂)).add ((hasDerivAt_pow 3 a).mul_const c₃)).add
          ((hasDerivAt_pow 4 a).mul_const c₄)
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      · norm_num
      · simp
    exact e1.unique (e2.congr_of_eventuallyEq (Eventually.of_forall h))
  constructor
  · have h2 := h1 0
    rw [zero_smul, add_zero] at h2
    have h3 : ⟪gradient F W, ξ⟫ = fderiv ℝ F W ξ :=
      InnerProductSpace.toDual_symm_apply
    rw [h3, h2]; ring
  · rw [inner_hessian hF (mem_univ W)]
    have e1 : HasDerivAt (fun a : ℝ => fderiv ℝ F (W + a • ξ) ξ) (fderiv ℝ (fderiv ℝ F) W ξ ξ) 0 := by
      have e2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) W) (W + (0:ℝ) • ξ) := by
        rw [zero_smul, add_zero]
        exact (hF.fderiv W (mem_univ W)).differentiableAt.hasFDerivAt
      have e3 : HasDerivAt (fun a : ℝ => fderiv ℝ F (W + a • ξ)) (fderiv ℝ (fderiv ℝ F) W ξ) 0 :=
        e2.comp_hasDerivAt (0:ℝ) (hline 0)
      simpa using e3.clm_apply (hasDerivAt_const (0:ℝ) ξ)
    have e2 : HasDerivAt (fun a : ℝ => c₁ + 2 * a * c₂ + 3 * a ^ 2 * c₃ + 4 * a ^ 3 * c₄) (2 * c₂) 0 := by
      have := ((((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const c₂).const_add c₁).add
        (((hasDerivAt_pow 2 (0:ℝ)).const_mul 3).mul_const c₃) |>.add
          (((hasDerivAt_pow 3 (0:ℝ)).const_mul 4).mul_const c₄)
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      · norm_num
      · simp
    exact e1.unique (e2.congr_of_eventuallyEq (Eventually.of_forall h1))

theorem ip_expand {m n : Type*} [Fintype m] [Fintype n] (E E₁ E₂ : Matrix m n ℝ) (a : ℝ) :
    1 / 2 * ip (E + a • E₁ + a ^ 2 • E₂) (E + a • E₁ + a ^ 2 • E₂) =
      1 / 2 * ip E E + a * ip E E₁ + a ^ 2 * (1 / 2 * ip E₁ E₁ + ip E E₂) + a ^ 3 * ip E₁ E₂ +
        a ^ 4 * (1 / 2 * ip E₂ E₂) := by
  simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right]
  rw [ip_comm E₁ E, ip_comm E₂ E, ip_comm E₂ E₁]; ring

/-- The product of the factors along a line in two layers. -/
theorem pre_line (W : Point (nPar d N)) {k l : ℕ} (hkl : k < l) (hl : l < N)
    (M : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) (M' : Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) (a : ℝ) :
    pre X (fac (W + a • vec N (one l M + one k M'))) N =
      pre X (fac W) N + a • var1 X N (fac W) k l M M' + a ^ 2 • var2 X N (fac W) k l M M' := by
  have h1 : seg (fac (W + a • vec N (one l M + one k M'))) 0 N =
      seg (fac W + one l (a • M) + one k (a • M')) 0 N := by
    refine seg_congr (fun i _ hi => ?_) (Nat.zero_le N)
    rw [fac_add_smul _ _ _ hi, smul_add, smul_one, smul_one, add_assoc]
  rw [pre, h1, seg_add_two _ (Nat.zero_le k) hkl hl, var1, var2]
  simp only [pre, suf, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, sq,
    Matrix.mul_assoc]
  abel

/-- The Hessian of the loss in a direction that changes two factors is the second variation
`sv`. -/
theorem hessian_loss (W : Point (nPar d N)) {k l : ℕ} (hkl : k < l) (hl : l < N)
    (M : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) (M' : Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) :
    ⟪fderiv ℝ (gradient (loss X Y)) W (vec N (one l M + one k M')), vec N (one l M + one k M')⟫ =
      sv X N Y (fac W) k l M M' := by
  have h := (deriv_of_quartic (analytic_loss (X := X) (Y := Y)) (W := W)
    (ξ := vec N (one l M + one k M')) fun a => by
      rw [loss, pre_line W hkl hl, show pre X (fac W) N + a • var1 X N (fac W) k l M M' +
        a ^ 2 • var2 X N (fac W) k l M M' - Y = (pre X (fac W) N - Y) + a • var1 X N (fac W) k l M M' +
          a ^ 2 • var2 X N (fac W) k l M M' by abel]
      exact ip_expand _ _ _ a).2
  rw [h, sv]; ring

/-- The product of the factors along a line in one layer. -/
theorem pre_line_one (W : Point (nPar d N)) {l : ℕ} (hl : l < N)
    (M : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) (a : ℝ) :
    pre X (fac (W + a • vec N (one l M))) N =
      pre X (fac W) N + a • (suf N (fac W) (l + 1) * M * pre X (fac W) l) := by
  have h1 : seg (fac (W + a • vec N (one l M))) 0 N = seg (fac W + one l (a • M)) 0 N := by
    refine seg_congr (fun i _ hi => ?_) (Nat.zero_le N)
    rw [fac_add_smul _ _ _ hi, smul_one]
  rw [pre, h1, seg_add_one _ (Nat.zero_le l) hl]
  simp only [pre, suf, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- The first variation of the loss. -/
theorem gradient_loss_inner (W : Point (nPar d N)) {l : ℕ} (hl : l < N)
    (M : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) :
    ⟪gradient (loss X Y) W, vec N (one l M)⟫ =
      ip (pre X (fac W) N - Y) (suf N (fac W) (l + 1) * M * pre X (fac W) l) := by
  exact (deriv_of_quartic (analytic_loss (X := X) (Y := Y)) (W := W) (ξ := vec N (one l M))
    (c₀ := 1 / 2 * ip (pre X (fac W) N - Y) (pre X (fac W) N - Y)) (c₂ := 1 / 2 * ip (suf N (fac W) (l + 1) * M * pre X (fac W) l)
      (suf N (fac W) (l + 1) * M * pre X (fac W) l)) (c₃ := 0) (c₄ := 0) fun a => by
      rw [loss, pre_line_one W hl, show pre X (fac W) N + a • (suf N (fac W) (l + 1) * M *
        pre X (fac W) l) - Y = (pre X (fac W) N - Y) + a • (suf N (fac W) (l + 1) * M *
          pre X (fac W) l) + a ^ 2 • 0 by rw [smul_zero]; abel]
      rw [ip_expand]; simp only [ip_zero_right]; ring).1

/-- The gradient of the loss with respect to the factor `A l`: `G_{l+1}` in Section 7.1. -/
def gradFac (X : Matrix (Fin (d 0)) (Fin p) ℝ) (Y : Matrix (Fin (d N)) (Fin p) ℝ) (A : Chain d) :
    Chain d := fun l =>
  (suf N A (l + 1))ᵀ * (pre X A N - Y) * (pre X A l)ᵀ

theorem gradient_loss (W : Point (nPar d N)) :
    gradient (loss X Y) W = vec N (gradFac X Y (fac W)) := by
  refine ext_idx fun i hi a b => ?_
  have h1 := gradient_loss_inner (X := X) (Y := Y) W hi (Matrix.single a b (1:ℝ))
  have h2 : ip (pre X (fac W) N - Y) (suf N (fac W) (i + 1) * Matrix.single a b (1:ℝ) * pre X (fac W) i) =
      ip (gradFac X Y (fac W) i) (Matrix.single a b (1:ℝ)) := by
    rw [ip_comm, ip_mul_right, ip_mul_left, ip_comm, gradFac, Matrix.mul_assoc]
  have h3 : ∀ M : Matrix (Fin (d (i + 1))) (Fin (d i)) ℝ, ip M (Matrix.single a b (1:ℝ)) = M a b := by
    intro M
    rw [ip, Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have h4 := inner_vec_one (N := N) (fac (gradient (loss X Y) W)) hi (Matrix.single a b (1:ℝ))
  rw [vec_fac, h1, h2, h3, h3, fac_apply _ hi] at h4
  rw [← h4, vec_apply]

end LinearFlow
