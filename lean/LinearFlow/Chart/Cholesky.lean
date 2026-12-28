module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Matrix.Basic

/-!
# Quadratic forms with analytic coefficients as sums of squares

A symmetric matrix that depends analytically on a parameter and is positive definite at one value of
the parameter is `Nᵀ N` near this value, with an analytic `N`. This is used for the normal form in the
proof of Lemma 8.1. The proof completes squares.
-/

@[expose] public section


open Filter Topology

noncomputable section
namespace LinearFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z₀ : E}

theorem analyticAt_sqrt {f : E → ℝ} (hf : AnalyticAt ℝ f z₀) (h : 0 < f z₀) :
    AnalyticAt ℝ (fun z => √(f z)) z₀ := by
  have h1 : AnalyticAt ℝ Real.sqrt (f z₀) := (Real.contDiffAt_sqrt (n := ⊤) h.ne').analyticAt
  exact h1.comp hf

/-- The quadratic form of a matrix. -/
def qf {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) : ℝ := ∑ i, ∑ j, y i * M i j * y j

theorem qf_succ {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hM : ∀ i j, M i j = M j i)
    (h0 : M 0 0 ≠ 0) (y : Fin (m + 1) → ℝ) :
    qf M y = M 0 0 * (y 0 + (∑ j : Fin m, M 0 j.succ * y j.succ) / M 0 0) ^ 2 +
      qf (Matrix.of fun i j : Fin m => M i.succ j.succ - M 0 i.succ * M 0 j.succ / M 0 0) fun j => y j.succ := by
  set v := ∑ j : Fin m, M 0 j.succ * y j.succ with hv
  have h1 : qf M y = y 0 * M 0 0 * y 0 + y 0 * v + v * y 0 +
      ∑ i : Fin m, ∑ j : Fin m, y i.succ * M i.succ j.succ * y j.succ := by
    rw [qf, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have e1 : ∑ i : Fin m, y 0 * M 0 i.succ * y i.succ = y 0 * v := by
      rw [hv, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i : Fin m, ∑ j, y i.succ * M i.succ j * y j =
        v * y 0 + ∑ i : Fin m, ∑ j : Fin m, y i.succ * M i.succ j.succ * y j.succ := by
      rw [hv, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ, hM i.succ 0]; ring
    rw [e1, e2]; ring
  have h2 : (qf (Matrix.of fun i j : Fin m => M i.succ j.succ - M 0 i.succ * M 0 j.succ / M 0 0) fun j => y j.succ) =
      ∑ i : Fin m, ∑ j : Fin m, y i.succ * M i.succ j.succ * y j.succ - v ^ 2 / M 0 0 := by
    have e : v ^ 2 / M 0 0 = ∑ i : Fin m, ∑ j : Fin m, y i.succ * (M 0 i.succ * M 0 j.succ / M 0 0) * y j.succ := by
      rw [sq, hv, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [qf, e, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.of_apply]; ring
  rw [h1, h2]
  field_simp
  ring

/-- **Analytic Cholesky factorization.** -/
theorem exists_cholesky (m : ℕ) : ∀ M : E → Matrix (Fin m) (Fin m) ℝ,
    (∀ i j, AnalyticAt ℝ (fun z => M z i j) z₀) → (∀ᶠ z in 𝓝 z₀, ∀ i j, M z i j = M z j i) →
    (∀ y : Fin m → ℝ, y ≠ 0 → 0 < qf (M z₀) y) →
    ∃ N : E → Matrix (Fin m) (Fin m) ℝ, (∀ i j, AnalyticAt ℝ (fun z => N z i j) z₀) ∧
      ∀ᶠ z in 𝓝 z₀, ∀ y, ∑ i, (∑ j, N z i j * y j) ^ 2 = qf (M z) y := by
  induction m with
  | zero => exact fun M _ _ _ => ⟨fun _ => 0, fun i => i.elim0, Eventually.of_forall fun z y => by simp [qf]⟩
  | succ m ih =>
    intro M hM hsymm hpos
    have hs₀ := hsymm.self_of_nhds
    have h00 : 0 < M z₀ 0 0 := by
      have h1 := hpos (Pi.single 0 1) (by simp)
      have h2 : qf (M z₀) (Pi.single 0 1) = M z₀ 0 0 := by
        rw [qf, Finset.sum_eq_single 0, Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · simp
      rwa [h2] at h1
    have hev : ∀ᶠ z in 𝓝 z₀, 0 < M z 0 0 := (hM 0 0).continuousAt.eventually_const_lt h00
    -- the Schur complement
    let M' : E → Matrix (Fin m) (Fin m) ℝ := fun z =>
      Matrix.of fun i j => M z i.succ j.succ - M z 0 i.succ * M z 0 j.succ / M z 0 0
    obtain ⟨N, hN, hNM⟩ := ih M'
      (fun i j => (hM _ _).sub (((hM _ _).mul (hM _ _)).div (hM 0 0) h00.ne'))
      (by
        filter_upwards [hsymm] with z hz i j
        simp only [M', Matrix.of_apply, hz i.succ j.succ]; ring)
      (by
        intro y hy
        let y' : Fin (m + 1) → ℝ := Fin.cons (-(∑ j : Fin m, M z₀ 0 j.succ * y j) / M z₀ 0 0) y
        have h1 : y' ≠ 0 := fun h => hy (funext fun j => by
          have := congrFun h j.succ; simpa [y'] using this)
        have h2 := hpos y' h1
        rw [qf_succ _ hs₀ h00.ne'] at h2
        have h3 : y' 0 + (∑ j : Fin m, M z₀ 0 j.succ * y' j.succ) / M z₀ 0 0 = 0 := by
          simp only [y', Fin.cons_zero, Fin.cons_succ]; ring
        rw [h3] at h2
        simpa [y'] using h2)
    refine ⟨fun z => Matrix.of fun i j => Fin.cases (Fin.cases (√(M z 0 0)) (fun j => M z 0 j.succ / √(M z 0 0)) j)
      (fun i => Fin.cases 0 (fun j => N z i j) j) i, fun i j => ?_, ?_⟩
    · have hsq := analyticAt_sqrt (hM 0 0) h00
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact hsq
        · exact (hM 0 j.succ).div hsq (Real.sqrt_pos.2 h00).ne'
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact analyticAt_const
        · exact hN i j
    · filter_upwards [hsymm, hev, hNM] with z hz h1 h2 y
      rw [qf_succ _ hz h1.ne', Fin.sum_univ_succ]
      have h3 := h2 fun j => y j.succ
      have h4 : ∀ i : Fin m, (∑ j : Fin (m + 1), (Matrix.of fun i j => Fin.cases (motive := fun _ => ℝ)
          (Fin.cases (motive := fun _ => ℝ) (√(M z 0 0)) (fun j => M z 0 j.succ / √(M z 0 0)) j)
          (fun i => Fin.cases (motive := fun _ => ℝ) 0 (fun j => N z i j) j) i) i.succ j * y j) =
          ∑ j : Fin m, N z i j * y j.succ := by
        intro i
        rw [Fin.sum_univ_succ]
        simp
      simp only [h4, h3]
      congr 1
      rw [Fin.sum_univ_succ]
      have h5 : 0 < √(M z 0 0) := Real.sqrt_pos.2 h1
      have h6 : √(M z 0 0) ^ 2 = M z 0 0 := Real.sq_sqrt h1.le
      have h7 : (∑ j : Fin m, M z 0 j.succ / √(M z 0 0) * y j.succ) =
          (∑ j : Fin m, M z 0 j.succ * y j.succ) / √(M z 0 0) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      show (√(M z 0 0) * y 0 + ∑ j : Fin m, M z 0 j.succ / √(M z 0 0) * y j.succ) ^ 2 = _
      rw [h7]
      have h8 : √(M z 0 0) * y 0 + (∑ j : Fin m, M z 0 j.succ * y j.succ) / √(M z 0 0) =
          √(M z 0 0) * (y 0 + (∑ j : Fin m, M z 0 j.succ * y j.succ) / M z 0 0) := by
        rw [← h6]; field_simp
        rw [Real.sqrt_sq h5.le]
      rw [h8, mul_pow, h6]

end LinearFlow
