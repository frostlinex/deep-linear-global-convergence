module

public import LinearFlow.Jets.Tail
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Lemma 4.1: the differential estimate

The estimate is uniform in the vector `ξ` and in all admissible divisors `μ`. Uniformity is
expressed by one filter on the tuples `(s, ξ, μ, U, A)`, where `s → ∞`, the frame `U` tends to
`R_*`, the diagonal entries `A` tend to `A^*`, and `μ` satisfies (4.4).
-/

@[expose] public section


open Set Filter Topology Finset Asymptotics WithLp
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- `α_j = μ_1 ⋯ μ_j`. The divisor `μ_{i+1}` of the text is `μ i` here. -/
def divs (μ : ℕ → ℝ) (j : ℕ) : ℝ := ∏ i ∈ range j, μ i

/-- Condition (4.4): `a_i ≤ μ_{i+1} ≤ 2 a_i` for `0 ≤ i < m`. -/
def Admissible (m : ℕ) (a : ℕ → ℝ) (μ : ℕ → ℝ) : Prop := ∀ i < m, a i ≤ μ i ∧ μ i ≤ 2 * a i

/-- The coordinates `y_i = U_iᵀ f_i / α_i` applied to a direction, equation (4.5). -/
def yv {n : ℕ} (blk : Fin n → ℕ) (Ls : ℕ → (E n) →L[ℝ] (E n)) (μ : ℕ → ℝ) (U : Fin n → E n)
    (ξ : E n) : E n := toLp 2 fun a => ⟪U a, Ls (blk a) ξ⟫ / divs μ (blk a)

/-- `w_i = U_iᵀ f_{i+1} / α_i` applied to a direction, equation (4.5). -/
def wv {n : ℕ} (blk : Fin n → ℕ) (Ls : ℕ → (E n) →L[ℝ] (E n)) (μ : ℕ → ℝ) (U : Fin n → E n)
    (ξ : E n) : E n := toLp 2 fun a => ⟪U a, Ls (blk a + 1) ξ⟫ / divs μ (blk a)

/-- The parameters of the estimate. -/
structure Param (n : ℕ) where
  s : ℝ
  ξ : E n
  μ : ℕ → ℝ
  U : Fin n → E n
  A : Fin n → ℝ

/-- `s → ∞`, `U → R_*`, `A → A^*`, with admissible divisors. -/
def tailFilter {n : ℕ} (m : ℕ) (sc : ℕ → ℝ → ℝ) (Rs : Fin n → E n) (As : Fin n → ℝ) :
    Filter (Param n) :=
  comap Param.s atTop ⊓ comap Param.U (𝓝 Rs) ⊓ comap Param.A (𝓝 As) ⊓
    𝓟 {p | Admissible m (fun i => sc i p.s) p.μ}

/-- `|f| ≤ C Y + o(1) N` with a constant that does not depend on the `o(1)`. -/
def Ctrl {T : Type*} (l : Filter T) (Y N f : T → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l, |f p| ≤ C * Y p + ε * N p

namespace Ctrl
variable {T : Type*} {l : Filter T} {Y N f g : T → ℝ}

theorem of_isLittleO (hN : ∀ p, 0 ≤ N p) (h : f =o[l] N) : Ctrl l Y N f := by
  refine ⟨0, le_rfl, fun ε hε => ?_⟩
  filter_upwards [h.def hε] with p hp
  simpa [abs_of_nonneg (hN p)] using hp

theorem of_le (hN : ∀ p, 0 ≤ N p) (h : ∀ p, |f p| ≤ Y p) : Ctrl l Y N f :=
  ⟨1, zero_le_one, fun ε hε => Eventually.of_forall fun p => by
    have := h p; have := hN p; nlinarith [mul_nonneg hε.le (hN p)]⟩

theorem add (hf : Ctrl l Y N f) (hg : Ctrl l Y N g) : Ctrl l Y N fun p => f p + g p := by
  obtain ⟨C, hC, h1⟩ := hf
  obtain ⟨D, hD, h2⟩ := hg
  refine ⟨C + D, by positivity, fun ε hε => ?_⟩
  filter_upwards [h1 (ε / 2) (by positivity), h2 (ε / 2) (by positivity)] with p h1 h2
  calc |f p + g p| ≤ |f p| + |g p| := abs_add_le _ _
    _ ≤ (C + D) * Y p + ε * N p := by nlinarith

theorem sum {ι : Type*} (t : Finset ι) (hN : ∀ p, 0 ≤ N p) {f : ι → T → ℝ}
    (h : ∀ i ∈ t, Ctrl l Y N (f i)) : Ctrl l Y N fun p => ∑ i ∈ t, f i p := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, fun ε hε => Eventually.of_forall fun p => ?_⟩
    simpa using mul_nonneg hε.le (hN p)
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem mul_bounded (hf : Ctrl l Y N f) (hg : g =O[l] fun _ => (1 : ℝ)) :
    Ctrl l Y N fun p => g p * f p := by
  obtain ⟨C, hC, h1⟩ := hf
  obtain ⟨K, hK, hg⟩ := hg.exists_pos
  refine ⟨K * C, by positivity, fun ε hε => ?_⟩
  filter_upwards [h1 (ε / K) (by positivity), hg.bound] with p h1 h2
  have h2' : |g p| ≤ K := by simpa using h2
  calc |g p * f p| = |g p| * |f p| := abs_mul _ _
    _ ≤ K * (C * Y p + ε / K * N p) := by
        apply mul_le_mul h2' h1 (abs_nonneg _) hK.le
    _ = K * C * Y p + ε * N p := by field_simp

theorem congr (hf : Ctrl l Y N f) (h : f =ᶠ[l] g) : Ctrl l Y N g := by
  obtain ⟨C, hC, h1⟩ := hf
  refine ⟨C, hC, fun ε hε => ?_⟩
  filter_upwards [h1 ε hε, h] with p h1 h2 using h2 ▸ h1

/-- If `N` itself is controlled, it is dominated by `Y`. -/
theorem absorb (hN : ∀ p, 0 ≤ N p) (h : Ctrl l Y N N) : N =O[l] Y := by
  obtain ⟨C, hC, h1⟩ := h
  refine IsBigO.of_bound (2 * C) ?_
  filter_upwards [h1 (1 / 2) (by norm_num)] with p hp
  rw [abs_of_nonneg (hN p)] at hp
  rw [Real.norm_of_nonneg (hN p), Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_left (le_abs_self (Y p)) hC
  nlinarith

end Ctrl

section filter
variable {n m : ℕ} {sc : ℕ → ℝ → ℝ} {Rs : Fin n → E n} {As : Fin n → ℝ}

theorem tailFilter_s : Tendsto Param.s (tailFilter m sc Rs As) atTop :=
  tendsto_comap.mono_left (inf_le_left.trans (inf_le_left.trans inf_le_left))

theorem tailFilter_U (a : Fin n) :
    Tendsto (fun p : Param n => p.U a) (tailFilter m sc Rs As) (𝓝 (Rs a)) :=
  ((continuous_apply a).tendsto Rs).comp
    (tendsto_comap.mono_left (inf_le_left.trans (inf_le_left.trans inf_le_right)))

theorem tailFilter_A (a : Fin n) :
    Tendsto (fun p : Param n => p.A a) (tailFilter m sc Rs As) (𝓝 (As a)) :=
  ((continuous_apply a).tendsto As).comp
    (tendsto_comap.mono_left (inf_le_left.trans inf_le_right))

theorem tailFilter_adm :
    ∀ᶠ p in tailFilter m sc Rs As, Admissible m (fun i => sc i p.s) p.μ :=
  mem_inf_of_right (mem_principal_self _)

/-- Unfolding a uniform statement: a time and a neighborhood of `(R_*, A^*)`. -/
theorem tailFilter_extract {P : Param n → Prop} (h : ∀ᶠ p in tailFilter m sc Rs As, P p) :
    ∃ δ > 0, ∀ᶠ s in atTop, ∀ (U : Fin n → E n) (A : Fin n → ℝ), (∀ a, ‖U a - Rs a‖ < δ) →
      (∀ a, |A a - As a| < δ) → ∀ μ, Admissible m (fun i => sc i s) μ → ∀ ξ, P ⟨s, ξ, μ, U, A⟩ := by
  rw [tailFilter, eventually_inf_principal, eventually_inf] at h
  obtain ⟨t₁, ht₁, t₂, ht₂, h⟩ := h
  rw [mem_inf_iff] at ht₁
  obtain ⟨u₁, ⟨v₁, hv₁, hu₁⟩, u₂, ⟨v₂, hv₂, hu₂⟩, rfl⟩ := ht₁
  obtain ⟨v₃, hv₃, hu₃⟩ := ht₂
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.mem_nhds_iff.1 hv₂
  obtain ⟨δ₃, hδ₃, hb₃⟩ := Metric.mem_nhds_iff.1 hv₃
  refine ⟨min δ₂ δ₃, lt_min hδ₂ hδ₃, ?_⟩
  filter_upwards [hv₁] with s hs U A hU hA μ hμ ξ
  refine h ⟨s, ξ, μ, U, A⟩ ⟨⟨hu₁ hs, hu₂ (hb₂ ?_)⟩, hu₃ (hb₃ ?_)⟩ hμ
  · rw [Metric.mem_ball, dist_pi_lt_iff hδ₂]
    exact fun a => by rw [dist_eq_norm]; exact (hU a).trans_le (min_le_left _ _)
  · rw [Metric.mem_ball, dist_pi_lt_iff hδ₃]
    exact fun a => by rw [Real.dist_eq]; exact (hA a).trans_le (min_le_right _ _)

end filter

end LinearFlow
