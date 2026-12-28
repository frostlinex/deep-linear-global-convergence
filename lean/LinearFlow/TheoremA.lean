module

public import LinearFlow.Defs
public import LinearFlow.TheoremAb
public import LinearFlow.Flow.Global
public import LinearFlow.Flow.Converge
public import LinearFlow.Network.Bounded
public import LinearFlow.Rates.Network
public import LinearFlow.Semialg.Structure
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Theorem A

`d 0, …, d N ≥ 1` are the widths, `N ≥ 2` is the depth, and `X`, `Y` are arbitrary real matrices with
`d 0` and `d N` rows and the same number `p` of columns. A point `W` of `Point (nPar d N) = ℝⁿ` lists the
entries of the factors, and `loss X Y W = ½ |W_N ⋯ W_1 X - Y|²`.

The theorems of this file have no hypotheses besides `N ≥ 2` and `d i ≥ 1`. The inputs that the paper
cites are available as proved theorems:
* the non-oscillation theorem of Do, Jentzen and Kuckuck is imported with its formal proof;
* Lemma 3.1 (controlled paths, in the paper from Valette's book) is proved in `Geometry/`;
* the Łojasiewicz inequality for the loss is proved in `Rates/`;
* the o-minimal structure of semialgebraic sets is constructed in `Semialg/` (Tarski-Seidenberg).
-/

@[expose] public section


open Matrix Set Filter Topology WithLp MeasureTheory
open DefinableGradient
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ} {N p : ℕ}

/-- The gradient inequality at the critical points of the loss, for every depth `N ≥ 2`. -/
theorem lojasiewicz (hN : 2 ≤ N) (X : Matrix (Fin (d 0)) (Fin p) ℝ) (Y : Matrix (Fin (d N)) (Fin p) ℝ)
    (W : Point (nPar d N)) (h : gradient (loss X Y) W = 0) : LojasiewiczAt (loss X Y) W := by
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  exact lojasiewicz_loss (by omega) X Y h

/-- **Theorem A(a).** The gradient flow of the loss has a unique solution on `[0,∞)` for every
initial tuple, and the solution converges to a critical point. No hypothesis is needed. -/
theorem flow_exists_and_converges (hN : 2 ≤ N) (X : Matrix (Fin (d 0)) (Fin p) ℝ)
    (Y : Matrix (Fin (d N)) (Fin p) ℝ) (W₀ : Point (nPar d N)) :
    ∃ x, IsFlowLine (loss X Y) univ x ∧ x 0 = W₀ ∧
      (∀ x', IsFlowLine (loss X Y) univ x' → x' 0 = W₀ → ∀ t, 0 ≤ t → x' t = x t) ∧
      ∃ Ws, Tendsto x atTop (𝓝 Ws) ∧ gradient (loss X Y) Ws = 0 := by
  obtain ⟨ρ, hρ⟩ := exists_uniform_bound hN X Y W₀
  obtain ⟨x, hx, hx0, hb⟩ := exists_flow_of_bound analytic_loss W₀ ρ fun χ hχ x h0 hx t ht =>
    hρ χ x ⟨hχ, hx⟩ h0 t ht
  obtain ⟨Ws, hWs⟩ := converges_of_bounded analytic_loss (lojasiewicz hN X Y) hx hb
  exact ⟨x, hx, hx0, fun x' hx' h' t ht => hx'.unique analytic_loss hx (h'.trans hx0.symm) ht, Ws, hWs,
    gradient_limit_eq_zero analytic_loss hx (mem_univ _) hWs⟩

theorem nPar_pos (hN : 1 ≤ N) (hd : ∀ i ≤ N, 1 ≤ d i) : 0 < nPar d N := by
  rw [nPar, Fintype.card_pos_iff]
  exact ⟨⟨⟨0, hN⟩, ⟨0, hd 1 hN⟩, ⟨0, hd 0 (Nat.zero_le N)⟩⟩⟩

/-- **Theorem A.** -/
theorem theoremA (hN : 2 ≤ N) (hd : ∀ i ≤ N, 1 ≤ d i)
    (X : Matrix (Fin (d 0)) (Fin p) ℝ) (Y : Matrix (Fin (d N)) (Fin p) ℝ) :
    -- (a) existence, uniqueness and convergence
    (∀ W₀ : Point (nPar d N), ∃ x, IsFlowLine (loss X Y) univ x ∧ x 0 = W₀ ∧
      (∀ x', IsFlowLine (loss X Y) univ x' → x' 0 = W₀ → ∀ t, 0 ≤ t → x' t = x t) ∧
      ∃ Ws, Tendsto x atTop (𝓝 Ws) ∧ gradient (loss X Y) Ws = 0) ∧
    -- (b) the initial tuples with a limit that is not a global minimizer
    (dimP (nonglobalSet X Y) ≤ ((nPar d N - 1 : ℕ) : ℝ≥0∞) ∧
      dimH (nonglobalSet X Y) ≤ ((nPar d N - 1 : ℕ) : ℝ≥0∞)) ∧
    (∀ x, IsNonglobal X Y x → ∃ l : EReal, 0 ≤ l ∧
      Tendsto (fun t => (topEig (loss X Y) x t : EReal)) atTop (𝓝 l)) ∧
    (dimP (flatSet X Y) ≤ ((nPar d N - 2 : ℕ) : ℝ≥0∞) ∧
      dimH (flatSet X Y) ≤ ((nPar d N - 2 : ℕ) : ℝ≥0∞)) :=
  ⟨flow_exists_and_converges hN X Y,
    nonglobal_dim semialgebraic hN (nPar_pos (by omega) hd) X Y (lojasiewicz hN X Y)⟩

/-- A set of Hausdorff dimension less than `n` in `ℝⁿ` is a null set. -/
theorem volume_eq_zero_of_dimH_lt {n : ℕ} {E : Set (Point n)} (h : dimH E < n) : volume E = 0 := by
  let e : Point n ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have h1 : dimH (e '' E) < (n : NNReal) := by
    rw [e.dimH_image]; exact_mod_cast h
  have h2 : volume (e '' E) = 0 := by
    refine measure_zero_of_dimH_lt (d := (n : NNReal)) ?_ h1
    have h3 : (μH[((n : NNReal) : ℝ)] : Measure (Fin n → ℝ)) = volume := by
      have := hausdorffMeasure_pi_real (ι := Fin n)
      simpa using this
    rw [h3]
  have h4 := (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.preimage_null h2
  exact measure_mono_null (fun x hx => mem_image_of_mem e hx) h4

/-- **Corollary.** For almost every initial tuple the trajectory converges to a global minimizer, and
the loss tends to its minimum. -/
theorem global_convergence_ae (hN : 2 ≤ N)
    (hd : ∀ i ≤ N, 1 ≤ d i) (X : Matrix (Fin (d 0)) (Fin p) ℝ) (Y : Matrix (Fin (d N)) (Fin p) ℝ) :
    ∀ᵐ W₀ ∂(volume : Measure (Point (nPar d N))), ∀ x, IsFlowLine (loss X Y) univ x → x 0 = W₀ →
      ∃ Ws, Tendsto x atTop (𝓝 Ws) ∧ IsGlobalMin X Y Ws ∧
        Tendsto (fun t => loss X Y (x t)) atTop (𝓝 (⨅ W, loss X Y W)) := by
  have hn := nPar_pos (by omega : 1 ≤ N) hd
  obtain ⟨ha, hb, -⟩ := theoremA hN hd X Y
  have h0 : volume (nonglobalSet X Y) = 0 := by
    refine volume_eq_zero_of_dimH_lt (hb.2.trans_lt ?_)
    exact_mod_cast (by omega : nPar d N - 1 < nPar d N)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with W₀ hW₀ x hx hx0
  obtain ⟨x', -, -, huniq, Ws, hlim, -⟩ := ha W₀
  have hlim' : Tendsto x atTop (𝓝 Ws) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht using (huniq x hx hx0 t ht).symm
  have hmin : IsGlobalMin X Y Ws := by
    by_contra h
    exact hW₀ ⟨x, ⟨hx, Ws, hlim', h⟩, hx0⟩
  refine ⟨Ws, hlim', hmin, ?_⟩
  have h1 : ⨅ W, loss X Y W = loss X Y Ws :=
    le_antisymm (ciInf_le ⟨loss X Y Ws, by rintro _ ⟨W, rfl⟩; exact hmin W⟩ Ws) (le_ciInf hmin)
  rw [h1]
  exact ((analytic_loss (X := X) (Y := Y)) Ws (mem_univ _)).continuousAt.tendsto.comp hlim'


end LinearFlow
