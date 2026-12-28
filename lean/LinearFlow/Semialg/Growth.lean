module

public import LinearFlow.Semialg.Structure
public import LinearFlow.Rates.Definable
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Polynomial

/-!
# The structure of semialgebraic sets is polynomially bounded

The value `f(t)` of a semialgebraic function is, for each `t`, a root of a nonzero polynomial in `y`
whose coefficients are polynomials in `t` from a finite list. Such roots are bounded by a power of `t`.
-/

@[expose] public section


open Set WithLp Filter Topology
open DefinableGradient

noncomputable section
namespace LinearFlow

/-- A polynomial is bounded by a power for large arguments. -/
theorem poly_le_pow (b : Polynomial ℝ) : ∃ m : ℕ, ∀ᶠ t in atTop, |b.eval t| ≤ t ^ m := by
  have h1 : (fun t => b.eval t) =O[atTop] fun t => (Polynomial.X ^ b.natDegree : Polynomial ℝ).eval t := by
    refine Polynomial.isBigO_atTop_of_degree_le _ _ ?_
    rw [Polynomial.degree_X_pow]; exact Polynomial.degree_le_natDegree
  obtain ⟨C, hC⟩ := h1.bound
  refine ⟨b.natDegree + 1, ?_⟩
  filter_upwards [hC, eventually_ge_atTop C, eventually_ge_atTop 1] with t h2 h3 h4
  have h5 : 0 ≤ t ^ b.natDegree := pow_nonneg (zero_le_one.trans h4) _
  simp only [Real.norm_eq_abs, Polynomial.eval_pow, Polynomial.eval_X, abs_of_nonneg h5] at h2
  calc |b.eval t| ≤ C * t ^ b.natDegree := h2
    _ ≤ t * t ^ b.natDegree := mul_le_mul_of_nonneg_right h3 h5
    _ = t ^ (b.natDegree + 1) := by ring

/-- A nonzero polynomial is bounded away from zero for large arguments. -/
theorem poly_ge_const {b : Polynomial ℝ} (hb : b ≠ 0) : ∃ c > 0, ∀ᶠ t in atTop, c ≤ |b.eval t| := by
  rcases le_or_gt b.degree 0 with h | h
  · rw [Polynomial.eq_C_of_degree_le_zero h] at hb ⊢
    refine ⟨|b.coeff 0|, abs_pos.2 fun h0 => hb (by rw [h0, Polynomial.C_0]), ?_⟩
    exact Eventually.of_forall fun t => by rw [Polynomial.eval_C]
  · exact ⟨1, one_pos, (Polynomial.abs_tendsto_atTop h).eventually_ge_atTop 1⟩

/-- For large `t` the roots of a nonzero polynomial with coefficients in `ℝ[t]` are bounded by a power
of `t`. -/
theorem no_large_root {q : Polynomial (Polynomial ℝ)} (hq : q ≠ 0) :
    ∃ k : ℕ, ∀ᶠ t in atTop, ∀ y : ℝ, t ^ k ≤ |y| → (q.map (Polynomial.evalRingHom t)).eval y ≠ 0 := by
  obtain ⟨c, hc, hlead⟩ := poly_ge_const (Polynomial.leadingCoeff_ne_zero.2 hq)
  choose m hm using fun i => poly_le_pow (q.coeff i)
  let M := (Finset.range q.natDegree).sup m
  refine ⟨M + 1, ?_⟩
  filter_upwards [hlead, (Finset.eventually_all (Finset.range q.natDegree)).2 fun i _ => hm i,
    eventually_ge_atTop 1, eventually_gt_atTop (q.natDegree / c)] with t h1 h2 h3 h4 y hy h0
  have hy1 : 1 ≤ |y| := (one_le_pow₀ h3).trans hy
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at h0
  have h5 : |∑ i ∈ Finset.range q.natDegree, Polynomial.evalRingHom t (q.coeff i) * y ^ i| * |y| ≤
      q.natDegree * t ^ M * |y| ^ q.natDegree := by
    calc |∑ i ∈ Finset.range q.natDegree, Polynomial.evalRingHom t (q.coeff i) * y ^ i| * |y|
        ≤ (∑ i ∈ Finset.range q.natDegree, |Polynomial.evalRingHom t (q.coeff i) * y ^ i|) * |y| :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ i ∈ Finset.range q.natDegree, |Polynomial.evalRingHom t (q.coeff i) * y ^ i| * |y| := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ Finset.range q.natDegree, t ^ M * |y| ^ q.natDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_pow, mul_assoc, ← pow_succ]
          refine mul_le_mul ((h2 i hi).trans ?_) (pow_le_pow_right₀ hy1 ?_) (by positivity) (by positivity)
          · exact pow_le_pow_right₀ h3 (Finset.le_sup hi)
          · have := Finset.mem_range.1 hi; omega
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have h6 : |∑ i ∈ Finset.range q.natDegree, Polynomial.evalRingHom t (q.coeff i) * y ^ i| =
      |q.leadingCoeff.eval t| * |y| ^ q.natDegree := by
    rw [eq_neg_of_add_eq_zero_left h0, abs_neg, abs_mul, abs_pow]; rfl
  rw [h6] at h5
  have h7 : 0 < |y| ^ q.natDegree := by positivity
  have h8 : |q.leadingCoeff.eval t| * |y| ≤ q.natDegree * t ^ M := by
    refine le_of_mul_le_mul_right ?_ h7
    linarith
  have h9 : c * t ^ (M + 1) ≤ q.natDegree * t ^ M :=
    (mul_le_mul h1 hy (by positivity) (abs_nonneg _)).trans h8
  rw [div_lt_iff₀ hc] at h4
  have h10 : 0 < t ^ M := by positivity
  have h11 : c * t ≤ q.natDegree := by
    refine le_of_mul_le_mul_right ?_ h10
    calc c * t * t ^ M = c * t ^ (M + 1) := by ring
      _ ≤ _ := h9
  linarith

/-- A continuous function without zeros on an interval has the same sign at both ends. -/
theorem ss_of_no_zero {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) (h : ∀ y ∈ Icc a b, g y ≠ 0) :
    SS (g a) (g b) := by
  have ha := h a (left_mem_Icc.2 hab)
  have hb := h b (right_mem_Icc.2 hab)
  have h1 : ¬ (g a < 0 ∧ 0 < g b) := fun ⟨h1, h2⟩ => by
    obtain ⟨y, hy, h0⟩ := intermediate_value_Icc hab hg.continuousOn ⟨h1.le, h2.le⟩
    exact h y hy h0
  have h2 : ¬ (0 < g a ∧ g b < 0) := fun ⟨h1, h2⟩ => by
    obtain ⟨y, hy, h0⟩ := intermediate_value_Icc' hab hg.continuousOn ⟨h2.le, h1.le⟩
    exact h y hy h0
  rcases ha.lt_or_gt with h3 | h3 <;> rcases hb.lt_or_gt with h4 | h4
  · exact ⟨⟨fun h => absurd h h3.not_gt, fun h => absurd h h4.not_gt⟩, ⟨fun _ => h4, fun _ => h3⟩⟩
  · exact absurd ⟨h3, h4⟩ h1
  · exact absurd ⟨h3, h4⟩ h2
  · exact ⟨⟨fun _ => h4, fun _ => h3⟩, ⟨fun h => absurd h h3.not_gt, fun h => absurd h h4.not_gt⟩⟩

/-- A polynomial in two variables as a polynomial in the second one. -/
def inSecond : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  MvPolynomial.aeval fun i => if i = 0 then Polynomial.C Polynomial.X else Polynomial.X

theorem eval_inSecond (p : MvPolynomial (Fin 2) ℝ) (t y : ℝ) :
    ((inSecond p).map (Polynomial.evalRingHom t)).eval y = MvPolynomial.eval ![t, y] p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval_C, inSecond, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, Polynomial.map_C,
      Polynomial.eval_C]
    simp
  | add p q hp hq => rw [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul, MvPolynomial.eval_X, inSecond,
      MvPolynomial.aeval_X]
    fin_cases i <;> simp

/-- **The structure of semialgebraic sets is polynomially bounded.** -/
theorem semialgebraic_polyBounded : PolyBounded semialgebraic := by
  intro f hf
  obtain ⟨s, hs⟩ : SemiAlg {p : Point 2 | p 1 = f (p 0)} := by
    have h1 : semialgebraic.DefSet {p : Point (1 + 1) | (toPt.symm p : ℝ × ℝ).2 = f (toPt.symm p : ℝ × ℝ).1} := hf
    rw [OMinimal.DefSet, dite_eq_left (by norm_num)] at h1
    exact h1
  have hk : ∀ p : MvPolynomial (Fin 2) ℝ, ∃ k : ℕ, ∀ᶠ t in atTop, inSecond p ≠ 0 →
      ∀ y : ℝ, t ^ k ≤ |y| → MvPolynomial.eval ![t, y] p ≠ 0 := by
    intro p
    by_cases h0 : inSecond p = 0
    · exact ⟨0, Eventually.of_forall fun t h => absurd h0 h⟩
    · obtain ⟨k, hk⟩ := no_large_root h0
      exact ⟨k, hk.mono fun t ht _ y hy => by rw [← eval_inSecond]; exact ht y hy⟩
  choose k hk using hk
  refine ⟨s.sup k, ?_⟩
  filter_upwards [(Finset.eventually_all s).2 fun p _ => hk p, eventually_ge_atTop 1] with t h1 h2
  by_contra hlt
  push Not at hlt
  -- the signs do not change if `f t` is moved away from zero
  have hsame : ∀ a b : ℝ, a ≤ b → (∀ y ∈ Icc a b, t ^ s.sup k ≤ |y|) →
      ∀ p ∈ s, SS (MvPolynomial.eval ![t, a] p) (MvPolynomial.eval ![t, b] p) := by
    intro a b hab hy p hp
    by_cases h0 : inSecond p = 0
    · have h3 : ∀ y, MvPolynomial.eval ![t, y] p = 0 := fun y => by rw [← eval_inSecond, h0]; simp
      rw [h3, h3]; exact SS.refl 0
    · have h3 : Continuous fun y => MvPolynomial.eval ![t, y] p := by
        have : (fun y => MvPolynomial.eval ![t, y] p) = fun y =>
            ((inSecond p).map (Polynomial.evalRingHom t)).eval y := funext fun y => (eval_inSecond p t y).symm
        rw [this]; exact Polynomial.continuous _
      exact ss_of_no_zero h3 hab fun y hy' => h1 p hp h0 y
        ((pow_le_pow_right₀ h2 (Finset.le_sup hp)).trans (hy y hy'))
  have hgraph : ∀ y, (∀ p ∈ s, SS (MvPolynomial.eval ![t, f t] p) (MvPolynomial.eval ![t, y] p)) → y = f t := by
    intro y hy
    have := hs (toLp 2 ![t, f t]) (toLp 2 ![t, y]) hy (by simp)
    simpa using this
  rcases le_total 0 (f t) with h3 | h3
  · rw [abs_of_nonneg h3] at hlt
    have h4 := hgraph (f t + 1) (hsame _ _ (by linarith) fun y hy => by
      rw [abs_of_nonneg (h3.trans hy.1)]; exact hlt.le.trans hy.1)
    linarith
  · rw [abs_of_nonpos h3] at hlt
    have h4 := hgraph (f t - 1) fun p hp => (hsame (f t - 1) (f t) (by linarith) (fun y hy => by
      rw [abs_of_nonpos (hy.2.trans h3)]; linarith [hy.2]) p hp).symm
    linarith


end LinearFlow
