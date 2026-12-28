module

public import LinearFlow.Sharp.Tools

/-!
# Proposition 9.4(a): the bound `n - 1` is attained

All widths are one and `X = Y = 1`. The loss is `½ (w_{N-1} ⋯ w_0 - 1)²`. The starts with
`w_1 = -w_0` and `w_i > w_0 > 0` for `i ≥ 2` form a relatively open subset of a hyperplane, and their
trajectories do not converge to a global minimizer.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp MeasureTheory
open DefinableGradient
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace LinearFlow

variable {N : ℕ}

/-- All widths are one. -/
abbrev ones : ℕ → ℕ := fun _ => 1

/-- The `1 × 1` matrix `1`. -/
abbrev unitData : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- The chain of numbers `w i`. -/
def numChain (w : ℕ → ℝ) : Chain ones := fun i => Matrix.of fun _ _ => w i

/-- The number in position `i`. -/
def num (W : Point (nPar ones N)) (i : ℕ) : ℝ := fac W i 0 0

/-- The same as a linear form. -/
def numL (N i : ℕ) : Point (nPar ones N) →L[ℝ] ℝ :=
  if h : i < N then EuclideanSpace.proj (𝕜 := ℝ) (idxEquiv ones N ⟨⟨i, h⟩, 0, 0⟩) else 0

theorem num_eq (W : Point (nPar ones N)) (i : ℕ) : num W i = numL N i W := by
  by_cases h : i < N
  · rw [numL, dite_eq_left h]; exact fac_apply W h 0 0
  · simp [num, numL, fac, h]

theorem continuous_num (i : ℕ) : Continuous fun W : Point (nPar ones N) => num W i := by
  simp only [num_eq]; exact (numL N i).continuous

theorem fac_eq_numChain (W : Point (nPar ones N)) : fac W = numChain (num W) := by
  funext i; ext a b
  show fac W i a b = fac W i 0 0
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]

theorem num_vec (w : ℕ → ℝ) {i : ℕ} (hi : i < N) : num (vec N (numChain w)) i = w i := by
  rw [num, fac_vec _ hi]; rfl

theorem seg_numChain (w : ℕ → ℝ) {k l : ℕ} (h : k ≤ l) (a b : Fin 1) :
    seg (numChain w) k l a b = ∏ i ∈ Finset.Ico k l, w i := by
  induction l, h using Nat.le_induction generalizing a with
  | base => rw [seg_self, Subsingleton.elim a b, Matrix.one_apply_eq]; simp
  | succ l hl ih =>
    rw [seg_succ _ hl, Matrix.mul_apply, Finset.prod_Ico_succ_top hl, mul_comm]
    simp [numChain, ih]

theorem pre_numChain (W : Point (nPar ones N)) (l : ℕ) :
    pre unitData (fac W) l 0 0 = ∏ i ∈ Finset.Ico 0 l, num W i := by
  rw [pre, Matrix.mul_one, fac_eq_numChain, seg_numChain _ (Nat.zero_le l)]

/-- The loss is `½ (w_{N-1} ⋯ w_0 - 1)²`. -/
theorem loss_ones (W : Point (nPar ones N)) :
    loss (d := ones) (N := N) unitData unitData W = 1 / 2 * (∏ i ∈ Finset.Ico 0 N, num W i - 1) ^ 2 := by
  rw [loss]
  simp only [ip, Finset.univ_unique, Finset.sum_singleton, Matrix.sub_apply]
  rw [Fin.default_eq_zero, pre_numChain]
  simp [sq]

theorem nPar_ones (N : ℕ) : nPar ones N = N := by simp [nPar_eq]

/-- The partial derivatives of the loss. -/
theorem num_gradient (W : Point (nPar ones N)) {i : ℕ} (hi : i < N) :
    num (gradient (loss (d := ones) (N := N) unitData unitData) W) i =
      (∏ j ∈ Finset.Ico (i + 1) N, num W j) * (∏ j ∈ Finset.Ico 0 N, num W j - 1) *
        ∏ j ∈ Finset.Ico 0 i, num W j := by
  have hs : suf N (fac W) (i + 1) 0 0 = ∏ j ∈ Finset.Ico (i + 1) N, num W j := by
    rw [suf, fac_eq_numChain, seg_numChain _ hi]
  rw [num, gradient_loss, fac_vec _ hi, gradFac]
  simp only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.transpose_apply,
    Matrix.sub_apply]
  show suf N (fac W) (i + 1) 0 0 * (pre unitData (fac W) N 0 0 - unitData 0 0) * pre unitData (fac W) i 0 0 = _
  rw [hs, pre_numChain, pre_numChain]; rfl

theorem ip_num (W : Point (nPar ones N)) (i : ℕ) : ip (fac W i) (fac W i) = num W i ^ 2 := by
  simp only [ip, Finset.univ_unique, Finset.sum_singleton]
  rw [sq]; rfl

theorem num_deriv {x : ℝ → Point (nPar ones N)} {F : Point (nPar ones N) → ℝ} (hx : IsFlowLine F univ x)
    (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => num (x t) i) (-num (gradient F (x t)) i) (Ici 0) t := by
  simp only [num_eq]
  exact ((numL N i).hasFDerivAt.comp_hasDerivWithinAt t (hx.deriv t ht)).congr_deriv (map_neg _ _)

/-- The hyperplane `w_1 = -w_0` is invariant. -/
theorem sum_invariant (hN : 2 ≤ N) {x : ℝ → Point (nPar ones N)}
    (hx : IsFlowLine (loss (d := ones) (N := N) unitData unitData) univ x) (h0 : num (x 0) 0 + num (x 0) 1 = 0)
    {T : ℝ} (hT : 0 ≤ T) : num (x T) 0 + num (x T) 1 = 0 := by
  -- the sum solves a linear equation
  let c : ℝ → ℝ := fun t => -((∏ j ∈ Finset.Ico 2 N, num (x t) j) * (∏ j ∈ Finset.Ico 0 N, num (x t) j - 1))
  have hsum : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => num (x t) 0 + num (x t) 1)
      (c t * (num (x t) 0 + num (x t) 1)) (Ici 0) t := by
    intro t ht
    refine ((num_deriv hx 0 ht).add (num_deriv hx 1 ht)).congr_deriv ?_
    rw [num_gradient _ (by omega), num_gradient _ (by omega),
      Finset.prod_eq_prod_Ico_succ_bot (by omega : 0 + 1 < N) (num (x t))]
    simp only [c]
    simp
    ring
  have hcont : ∀ i, ContinuousOn (fun t => num (x t) i) (Icc 0 T) := fun i t ht =>
    ((num_deriv hx i ht.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hcc : ContinuousOn c (Icc 0 T) :=
    ((continuousOn_finsetProd _ fun j _ => hcont j).mul
      ((continuousOn_finsetProd _ fun j _ => hcont j).sub continuousOn_const)).neg
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcc
  have h2 := ODE_solution_unique_of_mem_Icc_right (v := fun t y => c t * y) (s := fun _ => univ)
    (K := K.toNNReal) (a := 0) (b := T) (f := fun t => num (x t) 0 + num (x t) 1) (g := fun _ => (0:ℝ))
    (fun t ht => LipschitzOnWith.of_dist_le_mul fun y _ z _ => by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hK t (Ico_subset_Icc_self ht)).trans (Real.le_coe_toNNReal K)) (abs_nonneg _))
    ((hcont 0).add (hcont 1))
    (fun t ht => (hsum t ht.1).mono (Ici_subset_Ici.2 ht.1)) (fun _ _ => mem_univ _) continuousOn_const
    (fun t _ => by simpa using hasDerivWithinAt_const t (Ici t) (0:ℝ)) (fun _ _ => mem_univ _) h0
  exact h2 ⟨hT, le_rfl⟩

/-- The open set in the proof of Proposition 9.4(a). -/
def openA (N : ℕ) : Set (Point (nPar ones N)) :=
  {W | 0 < num W 0} ∩ ⋂ i ∈ Finset.Ico 2 N, {W | num W 0 < num W i}

theorem isOpen_openA : IsOpen (openA N) :=
  (isOpen_lt continuous_const (continuous_num 0)).inter
    (isOpen_biInter_finset fun i _ => isOpen_lt (continuous_num 0) (continuous_num i))

/-- The linear form `w_0 + w_1`. -/
def formA (N : ℕ) : Point (nPar ones N) →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ => numL N 0 + numL N 1

theorem formA_eq_zero {W : Point (nPar ones N)} : formA N W = 0 ↔ num W 0 + num W 1 = 0 := by
  constructor
  · intro h
    have := congrFun h 0
    simpa [formA, num_eq] using this
  · intro h
    funext i
    simpa [formA, num_eq] using h

/-- The starts in the relatively open set do not converge to global minimizers. -/
theorem subset_nonglobalSet (hN : 2 ≤ N) :
    openA N ∩ {W | formA N W = 0} ⊆ nonglobalSet (d := ones) (N := N) unitData unitData := by
  rintro W₀ ⟨⟨hpos, hU⟩, hE⟩
  simp only [mem_iInter, mem_ofPred_eq] at hU hpos hE
  obtain ⟨x, hx, hx0, -, Ws, hlim, -⟩ :=
    flow_exists_and_converges (d := ones) (N := N) hN unitData unitData W₀
  refine ⟨x, ⟨hx, Ws, hlim, fun hmin => ?_⟩, hx0⟩
  have h1 : num Ws 0 + num Ws 1 = 0 :=
    mem_of_limit hlim (K := {W | num W 0 + num W 1 = 0})
      (isClosed_eq ((continuous_num 0).add (continuous_num 1)) continuous_const)
      fun t ht => sum_invariant hN hx (by rw [hx0]; exact formA_eq_zero.1 hE) ht
  -- the other factors keep their sign
  have h2 : ∀ i ∈ Finset.Ico 2 N, 0 ≤ num Ws i := by
    intro i hi
    have hi' := Finset.mem_Ico.1 hi
    refine mem_of_limit hlim (K := {W | 0 ≤ num W i}) (isClosed_le continuous_const (continuous_num i))
      fun t ht => (pos_of_ne_zero (f := fun t => num (x t) i)
        (fun t ht => (num_deriv hx i ht).continuousWithinAt) ?_ (fun t ht h0 => ?_) ht).le
    · simp only [hx0]; exact hpos.trans (hU i hi)
    · have h3 := ip_const hx hi'.2 ht
      rw [ip_num, ip_num, ip_num, ip_num, hx0, h0] at h3
      nlinarith [hU i hi, sq_nonneg (num (x t) 0)]
  -- so the limit of the product is not positive, but the loss `0` is attained at `(1, …, 1)`
  have h4 : ∏ i ∈ Finset.Ico 0 N, num Ws i ≤ 0 := by
    rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : 0 < N), Finset.prod_eq_prod_Ico_succ_bot (by omega : 0 + 1 < N)]
    have h5 : 0 ≤ ∏ i ∈ Finset.Ico (0 + 1 + 1) N, num Ws i := Finset.prod_nonneg h2
    have h6 : num Ws (0 + 1) = -num Ws 0 := by rw [zero_add]; linarith
    rw [h6]
    nlinarith [mul_nonneg (sq_nonneg (num Ws 0)) h5]
  have h7 := hmin (vec N (numChain fun _ => 1))
  rw [loss_ones, loss_ones, Finset.prod_congr rfl fun i hi => num_vec (fun _ => 1) (Finset.mem_Ico.1 hi).2] at h7
  simp only [Finset.prod_const_one, sub_self] at h7
  nlinarith

theorem openA_nonempty (hN : 2 ≤ N) : ∃ W ∈ openA N, formA N W = 0 := by
  refine ⟨vec N (numChain fun i => if i = 0 then 1 else if i = 1 then -1 else 2), ⟨?_, ?_⟩, ?_⟩
  · show 0 < num _ 0
    rw [num_vec _ (by omega)]; norm_num
  · simp only [mem_iInter]
    intro i hi
    have hi' := Finset.mem_Ico.1 hi
    show num _ 0 < num _ i
    rw [num_vec _ (by omega), num_vec _ hi'.2, ite_eq_right (by omega : ¬ i = 0), ite_eq_right (by omega : ¬ i = 1)]
    norm_num
  · rw [formA_eq_zero, num_vec _ (by omega), num_vec _ (by omega)]; norm_num

theorem formA_surjective (hN : 2 ≤ N) : Function.Surjective (formA N) := by
  intro c
  refine ⟨vec N (numChain fun i => if i = 0 then c 0 else 0), funext fun i => ?_⟩
  rw [Subsingleton.elim i 0]
  show numL N 0 _ + numL N 1 _ = _
  rw [← num_eq, ← num_eq, num_vec _ (by omega), num_vec _ (by omega)]; simp

/-- **Proposition 9.4(a).** For widths one and `X = Y = 1`, the initial tuples whose limit is not a global
minimizer contain a nonempty relatively open subset of a hyperplane. -/
theorem sharp_first (hN : 2 ≤ N) :
    ∃ (L : Point (nPar ones N) →L[ℝ] (Fin 1 → ℝ)) (U : Set (Point (nPar ones N))),
      Function.Surjective L ∧ IsOpen U ∧ (∃ W ∈ U, L W = 0) ∧
        U ∩ {W | L W = 0} ⊆ nonglobalSet (d := ones) (N := N) unitData unitData :=
  ⟨formA N, openA N, formA_surjective hN, isOpen_openA, openA_nonempty hN, subset_nonglobalSet hN⟩

/-- **The bound `n - 1` in Theorem A is attained**, for every depth. -/
theorem nonglobalSet_dim_eq (hN : 2 ≤ N) :
    dimH (nonglobalSet (d := ones) (N := N) unitData unitData) = ((nPar ones N - 1 : ℕ) : ℝ≥0∞) ∧
      dimP (nonglobalSet (d := ones) (N := N) unitData unitData) = ((nPar ones N - 1 : ℕ) : ℝ≥0∞) := by
  obtain ⟨-, ⟨hP, hH⟩, -⟩ := theoremA (d := ones) (N := N) hN (fun _ _ => le_rfl) unitData unitData
  have h1 := (dimH_relOpen (formA N) (formA_surjective hN) isOpen_openA (openA_nonempty hN)).symm.le.trans
    (dimH_mono (subset_nonglobalSet hN))
  exact ⟨le_antisymm hH h1, le_antisymm hP (h1.trans (dimH_le_dimP _))⟩


end LinearFlow
