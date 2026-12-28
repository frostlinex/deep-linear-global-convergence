module

public import LinearFlow.Defs
public import LinearFlow.TheoremB
public import LinearFlow.Assembly.TopEig
public import LinearFlow.Network.TwoFunctions

/-!
# Theorem A(b)

The initial tuples whose trajectory converges to a point that is not a global minimizer of the
loss form a set of packing dimension at most `n - 1`. Along each of these trajectories the
largest eigenvalue `λ(t)` of `-(1+t) D²F(W(t))` has a limit in `[0,∞]`, and those with `λ(t) → 0`
form a set of packing dimension at most `n - 2`.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ} {N L p : ℕ} {S : OMinimal}

/-- Either some eigenvalue has a positive limit, or two functions of the family vanish at the
limit with differentials that are independent on the neutral subspace. -/
theorem nonglobal_cases (hL : 1 ≤ L) {X : Matrix (Fin (d 0)) (Fin p) ℝ}
    {Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ} (hn : 0 < nPar d (L + 1))
    {x : ℝ → Point (nPar d (L + 1))} (hx : IsFlowLine (loss X Y) univ x)
    {Ws : Point (nPar d (L + 1))} (hlim : Tendsto x atTop (𝓝 Ws)) (hnot : ¬ IsGlobalMin X Y Ws)
    (S : OMinimal) (hk : kPlus (loss X Y) x = 0) :
    EndpointCondition (netFamily X Y) 2 Ws (neutralSubspace (loss X Y) x) := by
  have hF := analytic_loss (X := X) (Y := Y)
  obtain ⟨m, blk, c, R, Rs, As, H, hinf⟩ := exists_tail hn hF isOpen_univ (definable_loss S) hx
    (mem_univ Ws) hlim
  obtain ⟨ε, hε0, hε, hlow⟩ := hessian_lower hF hx H hinf hk
  have hcrit := gradient_limit_eq_zero hF hx (mem_univ Ws) hlim
  -- the Hessian at the limit is positive semidefinite
  have hpsd : ∀ ξ, 0 ≤ ⟪fderiv ℝ (gradient (loss X Y)) Ws ξ, ξ⟫ := by
    intro ξ
    have h1 : Tendsto (fun t => ⟪fderiv ℝ (gradient (loss X Y)) (x t) ξ, ξ⟫) atTop
        (𝓝 ⟪fderiv ℝ (gradient (loss X Y)) Ws ξ, ξ⟫) := by
      have h2 : ContinuousAt (fderiv ℝ (gradient (loss X Y))) Ws :=
        ((analytic_gradient hF).fderiv Ws (mem_univ _)).continuousAt
      have h3 : Tendsto (fun t => fderiv ℝ (gradient (loss X Y)) (x t) ξ) atTop
          (𝓝 (fderiv ℝ (gradient (loss X Y)) Ws ξ)) :=
        ((ContinuousLinearMap.apply ℝ (Point (nPar d (L + 1))) ξ).continuous.tendsto _).comp
          (h2.tendsto.comp hlim)
      exact h3.inner tendsto_const_nhds
    have h4 : Tendsto (fun t => -(ε t * ‖ξ‖ ^ 2)) atTop (𝓝 0) := by
      simpa using (hε.mul_const (‖ξ‖ ^ 2)).neg
    refine le_of_tendsto_of_tendsto h4 h1 ?_
    filter_upwards [hlow, eventually_ge_atTop 0] with t h5 h6
    have h7 := h5 ξ
    have h8 : 0 ≤ ε t * ‖ξ‖ ^ 2 := mul_nonneg (hε0 t) (sq_nonneg _)
    by_contra h9
    push Not at h9
    nlinarith
  obtain ⟨r, C, ι, hdom, hgg, hint, hprj⟩ := saddle_frame hL hcrit hpsd hnot
  have hA : Approach X Y (ratM (Matrix.of C)) (ratM (Matrix.of ι)) x Ws ε :=
    ⟨hL, hlim, hdom, hε0, hε, hlow, hint⟩
  exact two_functions hA hgg hprj fun ξ ξs h1 h2 => mem_neutralSubspace hF hx H hinf hk h1 h2

/-- All three assertions, for one trajectory. -/
theorem nonglobal_spec (hN : 2 ≤ N) {X : Matrix (Fin (d 0)) (Fin p) ℝ}
    {Y : Matrix (Fin (d N)) (Fin p) ℝ} (hn : 0 < nPar d N) (S : OMinimal)
    {x : ℝ → Point (nPar d N)} (hx : IsNonglobal X Y x) :
    (∃ k, 1 ≤ k ∧ IsCompared (loss X Y) univ (netFamily X Y) k 0 x ∧
      ∃ l : EReal, 0 < l ∧ Tendsto (fun t => (topEig (loss X Y) x t : EReal)) atTop (𝓝 l)) ∨
    (IsCompared (loss X Y) univ (netFamily X Y) 0 2 x ∧ Tendsto (topEig (loss X Y) x) atTop (𝓝 0)) := by
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  obtain ⟨hflow, Ws, hlim, hnot⟩ := hx
  have hF := analytic_loss (X := X) (Y := Y)
  obtain ⟨m, blk, c, R, Rs, As, H, hinf⟩ := exists_tail hn hF isOpen_univ (definable_loss S) hflow
    (mem_univ Ws) hlim
  by_cases hk : kPlus (loss X Y) x = 0
  · right
    have hend := nonglobal_cases (by omega) hn hflow hlim hnot S hk
    have hcmp : IsCompared (loss X Y) univ (netFamily X Y) 0 2 x := ⟨hflow, ⟨Ws, mem_univ _, hlim, hend⟩, hk⟩
    refine ⟨hcmp, ?_⟩
    have h1 := (hcmp.add_le hF isOpen_univ (definable_loss S)).2
    obtain ⟨b, hb⟩ : (zeroIdx (loss X Y) x).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.1 h, Set.ncard_empty] at h1
      omega
    exact top_limit_zero hn hF hflow H hinf hk hb
  · left
    refine ⟨kPlus (loss X Y) x, Nat.one_le_iff_ne_zero.2 hk, ⟨hflow, ⟨Ws, mem_univ _, hlim, ?_⟩, rfl⟩,
      top_limit_pos hn hF hflow H hinf hk⟩
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, linearIndependent_empty_type⟩

/-- **Theorem A(b)**, for packing dimension and for Hausdorff dimension. -/
theorem nonglobal_dim (S : OMinimal) (hN : 2 ≤ N) (hn : 0 < nPar d N)
    (X : Matrix (Fin (d 0)) (Fin p) ℝ) (Y : Matrix (Fin (d N)) (Fin p) ℝ)
    (hloj : ∀ W, gradient (loss X Y) W = 0 → LojasiewiczAt (loss X Y) W) :
    Cov (IsNonglobal X Y) ((nPar d N - 1 : ℕ) : ℝ≥0∞) ∧
    (∀ x, IsNonglobal X Y x → ∃ l : EReal, 0 ≤ l ∧
      Tendsto (fun t => (topEig (loss X Y) x t : EReal)) atTop (𝓝 l)) ∧
    Cov (fun x => IsNonglobal X Y x ∧ Tendsto (topEig (loss X Y) x) atTop (𝓝 0))
      ((nPar d N - 2 : ℕ) : ℝ≥0∞) := by
  have hcmp : ∀ k ℓ, Cov (fun x => IsCompared (loss X Y) univ (netFamily X Y) k ℓ x)
      ((nPar d N - k - ℓ : ℕ) : ℝ≥0∞) := fun k ℓ =>
    (comparison_theorem S isOpen_univ analytic_loss (definable_loss S) (fun W _ => hloj W)
      (netFamily X Y) (countable_netFamily X Y) k ℓ).2
  refine ⟨?_, fun x hx => ?_, ?_⟩
  · refine Cov.mono (P' := fun x => ∃ z : {z : ℕ × ℕ // 1 ≤ z.1 + z.2},
      IsCompared (loss X Y) univ (netFamily X Y) z.1.1 z.1.2 x) (Cov.exists fun z => ?_) fun x hx => ?_
    · refine (hcmp z.1.1 z.1.2).le ?_
      have := z.2
      exact_mod_cast (by omega : nPar d N - z.1.1 - z.1.2 ≤ nPar d N - 1)
    · rcases nonglobal_spec hN hn S hx with ⟨k, hk, h, -⟩ | ⟨h, -⟩
      · exact ⟨⟨(k, 0), by simpa using hk⟩, h⟩
      · exact ⟨⟨(0, 2), by norm_num⟩, h⟩
  · rcases nonglobal_spec hN hn S hx with ⟨k, hk, -, l, hl, h⟩ | ⟨-, h⟩
    · exact ⟨l, hl.le, h⟩
    · exact ⟨0, le_rfl, by rw [← EReal.coe_zero]; exact EReal.tendsto_coe.2 h⟩
  · refine (Cov.mono (hcmp 0 2) fun x hx => ?_)
    rcases nonglobal_spec hN hn S hx.1 with ⟨k, hk, -, l, hl, h⟩ | ⟨h, -⟩
    · have h1 : Tendsto (fun t => (topEig (loss X Y) x t : EReal)) atTop (𝓝 ((0:ℝ) : EReal)) :=
        EReal.tendsto_coe.2 hx.2
      have h2 := tendsto_nhds_unique h h1
      rw [h2] at hl; exact absurd hl (by simp)
    · exact h


end LinearFlow
