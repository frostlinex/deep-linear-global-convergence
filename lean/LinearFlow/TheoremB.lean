module

public import LinearFlow.Assembly.FixedAccuracy
public import LinearFlow.Geometry.Lemma31

/-!
# Theorem B

Let `F` be real analytic on an open set `O ⊆ ℝⁿ`. The initial points of the solutions of
`x' = -∇F(x)` that converge in `O`, for which exactly `k` of the ordered eigenvalues of
`-(1+t) D²F(x(t))` have a limit in `(0,∞]`, and for which `ℓ` functions of a countable family
vanish at the limit point with differentials that are linearly independent on the neutral
subspace, form a set of packing dimension and of Hausdorff dimension at most `n - k - ℓ`.

The hypotheses besides these data are explicit:
* `S : OMinimal` is an o-minimal structure and `F` is definable in it on balls (`DefinableOnBalls`);
* the Łojasiewicz gradient inequality holds at the critical points of `F` in `O`.

The non-oscillation theorem of Do, Jentzen and Kuckuck is not a hypothesis. Its formal proof
is imported. Lemma 3.1 of the paper is not a hypothesis either. It is proved in
`Geometry/Lemma31.lean` for every o-minimal structure.
-/

@[expose] public section


open Set Filter Topology
open DefinableGradient
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace LinearFlow

variable {n k ℓ : ℕ} {S : OMinimal} {F : Point n → ℝ} {O : Set (Point n)} {𝓗 : Set (LocalFun O)}

/-- A set with at most one point has covers of exponent `0`. -/
theorem hasCovers_subsingleton {X : Type*} [MetricSpace X] {E : Set X} (h : E.Subsingleton) :
    HasCovers E 1 0 1 := fun T => by
  classical
  refine ⟨{E}, by simp, by simp, fun A hA x hx y hy => ?_⟩
  rw [Finset.mem_singleton.1 hA] at hx hy
  rw [h hx hy, dist_self]; positivity

/-- If there is a solution as in Theorem B, then `k + ℓ ≤ n`. -/
theorem IsCompared.add_le (hF : AnalyticOnNhd ℝ F O) (hO : IsOpen O) (hdef : DefinableOnBalls S F O)
    {x : ℝ → Point n} (hx : IsCompared F O 𝓗 k ℓ x) :
    k + (zeroIdx F x).ncard ≤ n ∧ ℓ ≤ (zeroIdx F x).ncard := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : k = 0 := by
      rw [← hx.count, kPlus]
      rw [Set.eq_empty_of_forall_notMem (s := {a : Fin 0 | _}) fun a => a.elim0, Set.ncard_empty]
    have h2 : (zeroIdx F x).ncard = 0 := by
      rw [Set.eq_empty_of_forall_notMem (s := zeroIdx F x) fun a => a.elim0, Set.ncard_empty]
    obtain ⟨xs, -, -, h, -, -, hind⟩ := hx.limit
    have h3 := hind.fintype_card_le_finrank
    rw [Fintype.card_fin] at h3
    have h4 : Module.finrank ℝ (neutralSubspace F x →ₗ[ℝ] ℝ) = 0 := by
      rw [Module.finrank_linearMap]
      have := Submodule.finrank_le (neutralSubspace F x)
      rw [finrank_euclideanSpace_fin] at this
      rw [Nat.le_zero.1 this, zero_mul]
    omega
  · obtain ⟨xs, -, -, -, m, blk, c, R, Rs, As, -, H, -, -, -, hpos, hker, h, -, -, hind⟩ :=
      exists_package hn hF hO hdef hx
    obtain ⟨ν, hν, hdual⟩ := exists_dualBound hind
    have h1 := hdual.finrank_strip hν
    have h2 := card_signs (blk := blk) (A := As) H.As_ne
    omega

/-- The bound (6.1) for all solutions with a fixed decay exponent and a fixed `k₀`. -/
theorem cov_accuracy (hn : 0 < n) (hS : ControlledPaths S) (hO : IsOpen O) (hF : AnalyticOnNhd ℝ F O)
    (hdef : DefinableOnBalls S F O) (h𝓗 : 𝓗.Countable) (N k₀ : ℕ) {γ ρ : ℝ} (hγ : 0 < γ)
    (hγβ : γ < βOf N) (hρ : 0 < ρ) :
    Cov (fun x => IsCompared F O 𝓗 k ℓ x ∧
        (∃ xs, Tendsto x atTop (𝓝 xs) ∧ ∀ᶠ s in atTop, Terminal F x xs N s) ∧ (zeroIdx F x).ncard = k₀)
      (ENNReal.ofReal ((ρ + (βOf N - γ) * (n - k - k₀ : ℕ) + βOf N * (k₀ - ℓ : ℕ)) / (βOf N - γ))) := by
  have := h𝓗.to_subtype
  refine Cov.mono (P' := fun x => ∃ a : Code n ℓ 𝓗, (decode hn a).Static k k₀ ∧ (decode hn a).Dyn γ S F N x) ?_
    fun x hx => exists_code hn hF hO hdef hγ hx.1 hx.2.1 hx.2.2
  refine Cov.exists fun a => ?_
  by_cases hz : (decode hn a).Static k k₀
  · exact (cov_frozen hn hF hO hS hdef hz hγ hγβ hρ).mono fun x hx => hx.2
  · exact Cov.of_false fun x hx => hz hx.1

theorem continuousAt_exponent {b : ℝ} (hb : b ≠ 0) (A B : ℝ) :
    ContinuousAt (fun r : ℝ => (r + (b - r) * A + b * B) / (b - r)) 0 := by
  have h1 : ContinuousAt (fun r : ℝ => r + (b - r) * A + b * B) 0 := by fun_prop
  have h2 : ContinuousAt (fun r : ℝ => b - r) 0 := by fun_prop
  exact h1.div h2 (by simpa using hb)

/-- Letting `γ` and `ρ` tend to `0` for fixed `β` and `k₀`. -/
theorem cov_limit (hn : 0 < n) (hS : ControlledPaths S) (hO : IsOpen O) (hF : AnalyticOnNhd ℝ F O)
    (hdef : DefinableOnBalls S F O) (h𝓗 : 𝓗.Countable) (N k₀ : ℕ) (h1 : k + k₀ ≤ n) (h2 : ℓ ≤ k₀) :
    Cov (fun x => IsCompared F O 𝓗 k ℓ x ∧
        (∃ xs, Tendsto x atTop (𝓝 xs) ∧ ∀ᶠ s in atTop, Terminal F x xs N s) ∧ (zeroIdx F x).ncard = k₀)
      ((n - k - ℓ : ℕ) : ℝ≥0∞) := by
  have hβ := βOf_pos N
  let G : ℝ → ℝ := fun r => (r + (βOf N - r) * (n - k - k₀ : ℕ) + βOf N * (k₀ - ℓ : ℕ)) / (βOf N - r)
  have hG0 : G 0 = ((n - k - ℓ : ℕ) : ℝ) := by
    have e1 : (n - k - ℓ : ℕ) = (n - k - k₀) + (k₀ - ℓ) := by omega
    simp only [G]
    rw [e1]; push_cast
    rw [sub_zero, zero_add, ← mul_add, mul_div_cancel_left₀ _ hβ.ne']
  have hGc : ContinuousAt G 0 := continuousAt_exponent hβ.ne' _ _
  have hr : Tendsto (fun j : ℕ => βOf N * (1 / ((j : ℝ) + 2))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j : ℕ => 1 / (((j + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have h4 := h3.const_mul (βOf N)
    rw [mul_zero] at h4
    refine h4.congr fun j => ?_
    push_cast; ring_nf
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (G (βOf N * (1 / ((j : ℝ) + 2))))) atTop
      (𝓝 ((n - k - ℓ : ℕ) : ℝ≥0∞)) := by
    have h3 := ENNReal.tendsto_ofReal (hGc.tendsto.comp hr)
    rw [hG0, ENNReal.ofReal_natCast] at h3
    exact h3
  have hcov : ∀ j : ℕ, Cov (fun x => IsCompared F O 𝓗 k ℓ x ∧
        (∃ xs, Tendsto x atTop (𝓝 xs) ∧ ∀ᶠ s in atTop, Terminal F x xs N s) ∧ (zeroIdx F x).ncard = k₀)
      (ENNReal.ofReal (G (βOf N * (1 / ((j : ℝ) + 2))))) := fun j => by
    have h3 : 0 < βOf N * (1 / ((j : ℝ) + 2)) := by positivity
    have h4 : βOf N * (1 / ((j : ℝ) + 2)) < βOf N := by
      refine mul_lt_of_lt_one_right hβ ?_
      rw [div_lt_one (by positivity)]
      have : (0:ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    exact cov_accuracy hn hS hO hF hdef h𝓗 N k₀ h3 h4 h3
  exact ⟨ge_of_tendsto' hlim fun j => (hcov j).1, ge_of_tendsto' hlim fun j => (hcov j).2⟩

/-- **Theorem B (comparison theorem).** -/
theorem comparison_theorem (S : OMinimal) {n : ℕ} {O : Set (Point n)}
    (hO : IsOpen O) {F : Point n → ℝ} (hF : AnalyticOnNhd ℝ F O) (hdef : DefinableOnBalls S F O)
    (hloj : ∀ y ∈ O, gradient F y = 0 → LojasiewiczAt F y) (𝓗 : Set (LocalFun O))
    (h𝓗 : 𝓗.Countable) (k ℓ : ℕ) :
    ((startSet F O 𝓗 k ℓ).Nonempty → k + ℓ ≤ n) ∧
      dimP (startSet F O 𝓗 k ℓ) ≤ ((n - k - ℓ : ℕ) : ℝ≥0∞) ∧
      dimH (startSet F O 𝓗 k ℓ) ≤ ((n - k - ℓ : ℕ) : ℝ≥0∞) := by
  have hS := controlledPaths S
  refine ⟨?_, ?_⟩
  · rintro ⟨y, x, hx, -⟩
    have := hx.add_le hF hO hdef; omega
  show Cov (fun x => IsCompared F O 𝓗 k ℓ x) ((n - k - ℓ : ℕ) : ℝ≥0∞)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- the space is a point
    have h1 : HasCovers {y : Point 0 | ∃ x, IsCompared F O 𝓗 k ℓ x ∧ x 0 = y} 1 0 1 :=
      hasCovers_subsingleton fun y _ z _ => Subsingleton.elim y z
    have h2 := dimP_le_of_covers one_pos one_pos h1
    have h3 := dimH_le_of_covers one_pos one_pos h1
    rw [zero_div, ENNReal.ofReal_zero] at h2 h3
    exact ⟨h2.trans zero_le, h3.trans zero_le⟩
  refine Cov.mono (P' := fun x => ∃ N k₀ : ℕ, IsCompared F O 𝓗 k ℓ x ∧
    (∃ xs, Tendsto x atTop (𝓝 xs) ∧ ∀ᶠ s in atTop, Terminal F x xs N s) ∧ (zeroIdx F x).ncard = k₀) ?_
    fun x hx => ?_
  swap
  · obtain ⟨xs, hxs, hlim, -⟩ := hx.limit
    obtain ⟨N, hN⟩ := exists_terminal hn hF hO hdef hloj hx.flow hxs hlim
    exact ⟨N, _, hx, ⟨xs, hlim, hN⟩, rfl⟩
  refine Cov.exists fun N => Cov.exists fun k₀ => ?_
  by_cases h : k + k₀ ≤ n ∧ ℓ ≤ k₀
  · exact cov_limit hn hS hO hF hdef h𝓗 N k₀ h.1 h.2
  · exact Cov.of_false fun x hx => h (hx.2.2 ▸ hx.1.add_le hF hO hdef)


end LinearFlow
