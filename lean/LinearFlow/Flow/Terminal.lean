module

public import LinearFlow.Flow.Decay
public import LinearFlow.Jets.Lemma41

/-!
# Proposition 2.2, equation (2.3): decay of all derivatives in `s`

The exponent is `β = 1/(N+1)`. The text allows any small positive rational number.
-/

@[expose] public section


open Set Filter Topology Asymptotics WithLp Finset
open DefinableGradient

noncomputable section
namespace LinearFlow

variable {n : ℕ} {S : OMinimal} {F : Point n → ℝ} {O : Set (Point n)} {x : ℝ → Point n}
  {xs : Point n}

/-- The root `q ↦ q^{1/(N+1)}`, extended by `0` to negative numbers. -/
def rootFn (N : ℕ) (q : ℝ) : ℝ := if 0 ≤ q then q ^ (((N + 1 : ℕ) : ℝ)⁻¹) else 0

theorem dfn_rootFn (N : ℕ) : Dfn S (rootFn N) := by
  refine Dfn.of_graph (P := fun p : ℝ × ℝ => (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ^ (N + 1) = p.1) ∨
    (p.1 < 0 ∧ p.2 = 0)) ?_ ?_
  · exact ((DefP.le (by fun_prop) (by fun_prop)).and ((DefP.le (by fun_prop) (by fun_prop)).and
      (DefP.eq (by fun_prop) (by fun_prop)))).or
      ((DefP.lt (by fun_prop) (by fun_prop)).and (DefP.eq (by fun_prop) (by fun_prop)))
  · intro q y
    rcases le_or_gt 0 q with hq | hq
    · simp only [hq, true_and, not_lt.2 hq, false_and, or_false, rootFn, ite_true]
      constructor
      · rintro ⟨h0, h1⟩
        rw [← h1, Real.pow_rpow_inv_natCast h0 (Nat.succ_ne_zero N)]
      · rintro rfl
        exact ⟨Real.rpow_nonneg hq _, Real.rpow_inv_natCast_pow hq (Nat.succ_ne_zero N)⟩
    · simp [not_le.2 hq, hq, rootFn]

theorem rootFn_exp (N : ℕ) (s : ℝ) : rootFn N (Real.exp s) = Real.exp ((((N + 1 : ℕ) : ℝ)⁻¹) * s) := by
  rw [rootFn, ite_eq_left (Real.exp_pos s).le, ← Real.exp_mul, mul_comm]

theorem jet_coord_iteratedDeriv (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x) (i : Fin n)
    (j : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv j (fun s => logTime x s i) s = jet F j (state x s) i := by
  have h2 : ∀ j ≤ j, ∀ s ∈ Set.Ioi (0:ℝ), HasDerivAt (fun s => jet F j (state x s) i)
      (jet F (j + 1) (state x s) i) s := fun j _ s hs =>
    (EuclideanSpace.proj i : Point n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hx.jet_deriv hF j hs)
  exact (tower_smooth (N := j) (g := fun j s => jet F j (state x s) i) isOpen_Ioi
    (fun k _ s hs => h2 k le_rfl s hs)).1 j le_rfl s hs

/-- **Proposition 2.2**, equation (2.3), up to any prescribed order `M`. The constant is `n`. -/
theorem terminal_estimate (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x) (hxs : xs ∈ O)
    (hlim : Tendsto x atTop (𝓝 xs)) (hT : Tame S x) (hloj : LojasiewiczAt F xs) :
    ∃ N : ℕ, ∀ M : ℕ, ∀ᶠ s in atTop,
      ‖logTime x s - xs‖ ≤ n * Real.exp (-(((N + 1 : ℕ) : ℝ)⁻¹) * s) ∧
      ∀ j, 1 ≤ j → j ≤ M → ‖jet F j (state x s)‖ ≤ n * Real.exp (-(((N + 1 : ℕ) : ℝ)⁻¹) * s) := by
  obtain ⟨ρ, hρ, C, hC, hrate⟩ := power_rate hF hx hxs hlim hloj
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hρ
  let β : ℝ := ((N + 1 : ℕ) : ℝ)⁻¹
  have hβ : 0 < β := by simp only [β]; positivity
  have hβρ : β < ρ := by simp only [β]; push_cast; simpa using hN
  refine ⟨N, fun M => ?_⟩
  -- the scaled differences
  let Υ : Fin n → ℝ → ℝ := fun i s => Real.exp (β * s) * (logTime x s i - xs i)
  have hΥ : ∀ i, Obs S x (Υ i) := fun i => by
    have h1 : Obs S x fun s => rootFn N (Real.exp s) := Obs.clock.map (dfn_rootFn N)
    have h2 : Obs S x fun s => logTime x s i - xs i :=
      (Obs.position.map (g := fun v : Point n => v i - xs i) (by fun_prop))
    refine (h1.mul h2).congr (Eventually.of_forall fun s => ?_)
    simp only [Υ, rootFn_exp, β]
  have hΥ0 : ∀ i, Tendsto (Υ i) atTop (𝓝 0) := fun i => by
    have h1 : Tendsto (fun s : ℝ => C * Real.exp (-(ρ - β) * s)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun s : ℝ => -(ρ - β) * s) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [tendsto_exp_sub_one.eventually hrate] with s hs
    have h3 : (1 + (Real.exp s - 1)) ^ (-ρ) = Real.exp (-ρ * s) := by
      rw [add_sub_cancel, ← Real.exp_mul, mul_comm]
    rw [h3] at hs
    have h4 : |logTime x s i - xs i| ≤ C * Real.exp (-ρ * s) :=
      (PiLp.norm_apply_le (logTime x s - xs) i).trans hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (β * s) * |logTime x s i - xs i| ≤ Real.exp (β * s) * (C * Real.exp (-ρ * s)) := by
          gcongr
      _ = C * Real.exp (-(ρ - β) * s) := by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf
  -- all derivatives of `x - x_*`
  have hder : ∀ i j, ∀ᶠ s in atTop,
      |iteratedDeriv j (fun s => logTime x s i - xs i) s| ≤ Real.exp (-β * s) := by
    intro i j
    have h1 : Tendsto (fun s => ∑ l ∈ range (j + 1), (j.choose l : ℝ) * (-β) ^ l *
        iteratedDeriv (j - l) (Υ i) s) atTop (𝓝 0) := by
      have h2 : ∀ l ∈ range (j + 1), Tendsto (fun s => (j.choose l : ℝ) * (-β) ^ l *
          iteratedDeriv (j - l) (Υ i) s) atTop (𝓝 0) := by
        intro l _
        have h3 : Tendsto (iteratedDeriv (j - l) (Υ i)) atTop (𝓝 0) := by
          rcases Nat.eq_zero_or_pos (j - l) with h | h
          · rw [h, iteratedDeriv_zero]; exact hΥ0 i
          · obtain ⟨k, hk⟩ : ∃ k, j - l = k + 1 := ⟨j - l - 1, by omega⟩
            rw [hk]; exact (hΥ i).iteratedDeriv_tendsto_zero hT (hΥ0 i) k
        simpa using h3.const_mul ((j.choose l : ℝ) * (-β) ^ l)
      simpa using tendsto_finsetSum _ h2
    filter_upwards [h1.norm.eventually_lt_const (show ‖(0:ℝ)‖ < 1 by simp), (hΥ i).contDiffAt hT j]
      with s h2 h3
    have h4 : (fun s => logTime x s i - xs i) = fun s => Real.exp (-β * s) * Υ i s := by
      funext s
      simp only [Υ]
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rw [h4, iteratedDeriv_fun_mul (by fun_prop) h3]
    have h5 : ∀ l, iteratedDeriv l (fun s => Real.exp (-β * s)) s = (-β) ^ l * Real.exp (-β * s) :=
      fun l => by rw [iteratedDeriv_exp_const_mul]
    have h6 : ∑ l ∈ range (j + 1), (j.choose l : ℝ) * iteratedDeriv l (fun s => Real.exp (-β * s)) s *
        iteratedDeriv (j - l) (Υ i) s = Real.exp (-β * s) * ∑ l ∈ range (j + 1),
          (j.choose l : ℝ) * (-β) ^ l * iteratedDeriv (j - l) (Υ i) s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [h5]; ring
    rw [h6, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le h2.le
  have hall : ∀ᶠ s in atTop, ∀ j ∈ range (M + 1), ∀ i,
      |iteratedDeriv j (fun s => logTime x s i - xs i) s| ≤ Real.exp (-β * s) :=
    (Finset.eventually_all _).2 fun j _ => eventually_all.2 fun i => hder i j
  filter_upwards [hall, eventually_gt_atTop 0] with s hs hs0
  have hsum : ∀ v : Point n, (∀ i, |v i| ≤ Real.exp (-β * s)) → ‖v‖ ≤ n * Real.exp (-β * s) := by
    intro v hv
    refine (norm_le_sum_abs v).trans ((Finset.sum_le_sum fun i _ => hv i).trans ?_)
    simp
  refine ⟨hsum _ fun i => ?_, fun j hj1 hjM => hsum _ fun i => ?_⟩
  · simpa using hs 0 (by simp) i
  · have h1 := hs j (by simp; omega) i
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h2 : iteratedDeriv (k + 1) (fun s => logTime x s i - xs i) s =
        iteratedDeriv (k + 1) (fun s => logTime x s i) s := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      congr 1
      funext t
      exact deriv_sub_const _
    rw [h2, jet_coord_iteratedDeriv hF hx i (k + 1) hs0] at h1
    exact h1

end LinearFlow
