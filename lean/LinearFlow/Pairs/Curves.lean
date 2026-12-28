module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Lemma 5.2: a small set of common divisor curves

`exists_codes` constructs, for every horizon `T`, at most `C e^{ρT}` tuples of piecewise linear
functions that approximate all functions `χ_i s + l_i(s)` with `l_i` `ω`-Lipschitz.
-/

@[expose] public section


open Set Filter Topology

noncomputable section
namespace LinearFlow

/-- `v ↦ max 0 (min 1 v)`. -/
def clamp (v : ℝ) : ℝ := max 0 (min 1 v)

theorem clamp_of_le {v : ℝ} (h : v ≤ 0) : clamp v = 0 := by
  unfold clamp; rw [min_eq_right (h.trans zero_le_one), max_eq_left h]

theorem clamp_of_ge {v : ℝ} (h : 1 ≤ v) : clamp v = 1 := by
  unfold clamp; rw [min_eq_left h, max_eq_right zero_le_one]

theorem clamp_of_mem {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : clamp v = v := by
  unfold clamp; rw [min_eq_right h1, max_eq_right h0]

theorem continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

/-- Piecewise linear interpolation with first value `a` and increments `d j`, in the variable
`u` that counts steps. -/
def interp (K : ℕ) (a : ℝ) (d : ℕ → ℝ) (u : ℝ) : ℝ := a + ∑ j ∈ Finset.range K, d j * clamp (u - j)

theorem continuous_interp (K : ℕ) (a : ℝ) (d : ℕ → ℝ) : Continuous (interp K a d) := by
  have h1 : Continuous fun u : ℝ => ∑ j ∈ Finset.range K, d j * clamp (u - j) := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul (continuous_clamp.comp (continuous_id.sub continuous_const))
  exact h1.const_add a

/-- On the `k`-th step the interpolation is affine. -/
theorem interp_eq {K k : ℕ} (hk : k < K) (a : ℝ) (d : ℕ → ℝ) {u : ℝ} (h0 : (k : ℝ) ≤ u)
    (h1 : u ≤ k + 1) :
    interp K a d u = a + ∑ j ∈ Finset.range k, d j + d k * (u - k) := by
  unfold interp
  have hsplit : ∑ j ∈ Finset.range K, d j * clamp (u - j) =
      ∑ j ∈ Finset.range (k + 1), d j * clamp (u - j) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hk)
    intro j _ hj
    have hj' : k + 1 ≤ j := by simpa using hj
    have : ((k + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hj'
    rw [clamp_of_le (by push_cast at this; linarith), mul_zero]
  rw [hsplit, Finset.sum_range_succ, clamp_of_mem (by linarith) (by linarith), add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j + 1 ≤ k := by simpa using hj
  have : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hj'
  rw [clamp_of_ge (by push_cast at this; linarith), mul_one]

/-- The right derivative of the interpolation is the slope of the current step. -/
theorem interp_hasDerivWithinAt {K k : ℕ} (hk : k < K) (a : ℝ) (d : ℕ → ℝ) {u : ℝ}
    (h0 : (k : ℝ) ≤ u) (h1 : u < k + 1) :
    HasDerivWithinAt (interp K a d) (d k) (Ici u) u := by
  have h2 : HasDerivWithinAt (fun u => a + ∑ j ∈ Finset.range k, d j + d k * (u - k)) (d k) (Ici u) u := by
    have h3 := (((hasDerivAt_id' u).sub_const (k:ℝ)).const_mul (d k)).const_add
      (a + ∑ j ∈ Finset.range k, d j)
    simpa using h3.hasDerivWithinAt
  refine h2.congr_of_eventuallyEq ?_ (interp_eq hk a d h0 h1.le)
  have h4 : Iio ((k : ℝ) + 1) ∈ 𝓝[Ici u] u := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)
  filter_upwards [h4, self_mem_nhdsWithin] with r hr hr'
  exact interp_eq hk a d (h0.trans hr') (le_of_lt hr)

/-- One curve: `χ s` plus a rounded piecewise linear correction with mesh `h`. -/
def codeCurve (χ ϑ h s₀ : ℝ) (K : ℕ) (a : ℝ) (d : ℕ → ℝ) (s : ℝ) : ℝ :=
  χ * s + ϑ / 4 * interp K a d ((s - s₀) / h)

theorem continuous_codeCurve (χ ϑ h s₀ : ℝ) (K : ℕ) (a : ℝ) (d : ℕ → ℝ) :
    Continuous (codeCurve χ ϑ h s₀ K a d) :=
  (continuous_const.mul continuous_id).add (continuous_const.mul
    ((continuous_interp K a d).comp ((continuous_id.sub continuous_const).div_const _)))

/-- The right derivatives of a curve are at most `1 + 2 ω ≤ 3`. -/
theorem codeCurve_deriv {χ ϑ h ω s₀ s a : ℝ} {K : ℕ} {d : ℕ → ℝ} (hχ : χ ∈ Icc (0:ℝ) 1) (hω : 0 < ω)
    (hω1 : ω ≤ 1) (hh : 0 < h) (hωh : ω * h = ϑ / 4) (hd : ∀ j, |d j| ≤ 2)
    (hu0 : 0 ≤ (s - s₀) / h) (huK : (s - s₀) / h < K) :
    ∃ e : ℝ, |e| ≤ 3 ∧ HasDerivWithinAt (codeCurve χ ϑ h s₀ K a d) e (Ici s) s := by
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊(s - s₀) / h⌋₊ := ⟨_, rfl⟩
  have hk0 : (k : ℝ) ≤ (s - s₀) / h := hk ▸ Nat.floor_le hu0
  have hk1 : (s - s₀) / h < k + 1 := hk ▸ Nat.lt_floor_add_one _
  have hkK : k < K := by exact_mod_cast hk0.trans_lt huK
  refine ⟨χ + ϑ / 4 * (d k * (1 / h)), ?_, ?_⟩
  · have h1 : ϑ / 4 * (d k * (1 / h)) = ω * d k := by rw [← hωh]; field_simp
    rw [h1]
    have h3 := hd k
    calc |χ + ω * d k| ≤ |χ| + |ω * d k| := abs_add_le _ _
      _ ≤ 1 + 1 * 2 := by
          rw [abs_mul, abs_of_nonneg hχ.1, abs_of_pos hω]
          exact add_le_add hχ.2 (mul_le_mul hω1 h3 (abs_nonneg _) zero_le_one)
      _ = 3 := by norm_num
  · have h1 : HasDerivWithinAt (fun s => (s - s₀) / h) (1 / h) (Ici s) s :=
      (((hasDerivAt_id' s).sub_const s₀).div_const h).hasDerivWithinAt
    have h2 : MapsTo (fun s => (s - s₀) / h) (Ici s) (Ici ((s - s₀) / h)) := fun r hr =>
      div_le_div_of_nonneg_right (by have : s ≤ r := hr; linarith) hh.le
    have h3 : HasDerivWithinAt (fun r => interp K a d ((r - s₀) / h)) (d k * (1 / h)) (Ici s) s :=
      HasDerivWithinAt.comp (h₂ := interp K a d) (h := fun r => (r - s₀) / h) s
        (interp_hasDerivWithinAt hkK a d hk0 hk1) h1 h2
    have h4 : HasDerivWithinAt (fun s => χ * s) χ (Ici s) s := by
      simpa using ((hasDerivAt_id' s).const_mul χ).hasDerivWithinAt
    have h5 := h4.fun_add (h3.const_mul (ϑ / 4))
    exact h5

/-- Rounding the samples of an `ω`-Lipschitz function to multiples of `ϑ/4`. -/
theorem exists_rounding {ϑ h ω s₀ L₀ : ℝ} (hω : 0 < ω) (hϑ : 0 < ϑ) (hh : 0 < h)
    (hωh : ω * h = ϑ / 4) {l : ℝ → ℝ} (hl0 : |l s₀| ≤ L₀)
    (hlL : ∀ s ≥ s₀, ∀ s' ≥ s₀, |l s - l s'| ≤ ω * |s - s'|) :
    ∃ r : ℕ → ℤ, |(r 0 : ℝ)| ≤ 4 * L₀ / ϑ + 1 ∧ (∀ k, |r (k + 1) - r k| ≤ 2) ∧
      ∀ (K : ℕ) (d : ℕ → ℝ), (∀ j < K, d j = (r (j + 1) : ℝ) - r j) → ∀ (χ s : ℝ), s₀ ≤ s →
        (s - s₀) / h < K → |codeCurve χ ϑ h s₀ K (r 0) d s - (χ * s + l s)| ≤ ϑ := by
  have hq : 0 < ϑ / 4 := by positivity
  let t : ℕ → ℝ := fun k => s₀ + k * h
  have ht : ∀ k, s₀ ≤ t k := fun k => by
    have : 0 ≤ (k:ℝ) * h := by positivity
    simp only [t]; linarith
  let r : ℕ → ℤ := fun k => round (l (t k) / (ϑ / 4))
  have hr : ∀ k, |ϑ / 4 * (r k : ℝ) - l (t k)| ≤ ϑ / 8 := fun k => by
    have h1 := abs_sub_round (l (t k) / (ϑ / 4))
    have h2 : ϑ / 4 * (r k : ℝ) - l (t k) =
        -(ϑ / 4 * (l (t k) / (ϑ / 4) - round (l (t k) / (ϑ / 4)))) := by
      simp only [r]; field_simp; ring
    rw [h2, abs_neg, abs_mul, abs_of_pos hq]
    calc ϑ / 4 * |l (t k) / (ϑ / 4) - round (l (t k) / (ϑ / 4))| ≤ ϑ / 4 * (1 / 2) := by gcongr
      _ = ϑ / 8 := by ring
  refine ⟨r, ?_, fun k => ?_, ?_⟩
  · have h1 := hr 0
    have h3 : t 0 = s₀ := by simp [t]
    rw [h3] at h1
    have h4 : |ϑ / 4 * (r 0 : ℝ)| ≤ L₀ + ϑ / 8 := by
      rw [abs_le] at h1 hl0 ⊢
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hq] at h4
    have h5 : |(r 0 : ℝ)| = (4 / ϑ) * (ϑ / 4 * |(r 0 : ℝ)|) := by field_simp
    have h6 : 4 * L₀ / ϑ + 1 = (4 / ϑ) * (L₀ + ϑ / 4) := by field_simp
    rw [h5, h6]
    gcongr
    linarith
  · have h1 := hr k
    have h2 := hr (k + 1)
    have h3 := hlL (t (k + 1)) (ht _) (t k) (ht _)
    have h4 : |t (k + 1) - t k| = h := by
      simp only [t]; push_cast
      rw [show s₀ + ((k:ℝ) + 1) * h - (s₀ + k * h) = h by ring, abs_of_pos hh]
    rw [h4, hωh] at h3
    have h5 : |ϑ / 4 * ((r (k + 1) : ℝ) - r k)| ≤ ϑ / 2 := by
      rw [abs_le] at h1 h2 h3 ⊢
      constructor <;> nlinarith
    rw [abs_mul, abs_of_pos hq] at h5
    have h6 : |((r (k + 1) : ℝ) - r k)| ≤ 2 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    exact_mod_cast h6
  · intro K d hd χ s hs huK
    have hu0 : 0 ≤ (s - s₀) / h := div_nonneg (by linarith) hh.le
    obtain ⟨k, hk⟩ : ∃ k, k = ⌊(s - s₀) / h⌋₊ := ⟨_, rfl⟩
    have hk0 : (k : ℝ) ≤ (s - s₀) / h := hk ▸ Nat.floor_le hu0
    have hk1 : (s - s₀) / h < k + 1 := hk ▸ Nat.lt_floor_add_one _
    have hkK : k < K := by exact_mod_cast hk0.trans_lt huK
    obtain ⟨v, hv⟩ : ∃ v, v = (s - s₀) / h - k := ⟨_, rfl⟩
    have hv0 : 0 ≤ v := by rw [hv]; linarith
    have hv1 : v ≤ 1 := by rw [hv]; linarith
    have h1 : interp K (r 0) d ((s - s₀) / h) = r k + ((r (k + 1) : ℝ) - r k) * v := by
      rw [interp_eq hkK _ _ hk0 hk1.le, ← hv]
      have h3 : ∑ j ∈ Finset.range k, d j = (r k : ℝ) - r 0 := by
        rw [Finset.sum_congr rfl fun j hj => hd j (by simp at hj; omega)]
        exact Finset.sum_range_sub (fun j => (r j : ℝ)) k
      rw [h3, hd k hkK]
      ring
    have hsv : s = t k + v * h := by rw [hv]; simp only [t]; field_simp; ring
    have hd1 : |l (t k) - l s| ≤ ϑ / 4 := by
      refine (hlL _ (ht k) s hs).trans ?_
      have : |t k - s| ≤ h := by
        rw [hsv, show t k - (t k + v * h) = -(v * h) by ring, abs_neg, abs_of_nonneg (by positivity)]
        nlinarith
      calc ω * |t k - s| ≤ ω * h := by gcongr
        _ = ϑ / 4 := hωh
    have hd2 : |l (t (k + 1)) - l s| ≤ ϑ / 4 := by
      refine (hlL _ (ht (k + 1)) s hs).trans ?_
      have : |t (k + 1) - s| ≤ h := by
        have e : t (k + 1) - s = (1 - v) * h := by rw [hsv]; simp only [t]; push_cast; ring
        rw [e, abs_of_nonneg (mul_nonneg (by linarith) hh.le)]
        nlinarith
      calc ω * |t (k + 1) - s| ≤ ω * h := by gcongr
        _ = ϑ / 4 := hωh
    have e1 := hr k
    have e2 := hr (k + 1)
    rw [codeCurve, h1]
    have e3 : χ * s + ϑ / 4 * (r k + ((r (k + 1) : ℝ) - r k) * v) - (χ * s + l s) =
        (1 - v) * (ϑ / 4 * r k - l (t k)) + (1 - v) * (l (t k) - l s) +
        (v * (ϑ / 4 * r (k + 1) - l (t (k + 1))) + v * (l (t (k + 1)) - l s)) := by ring
    rw [e3]
    have hw : 0 ≤ 1 - v := by linarith
    have b1 : |(1 - v) * (ϑ / 4 * r k - l (t k))| ≤ (1 - v) * (ϑ / 8) := by
      rw [abs_mul, abs_of_nonneg hw]; gcongr
    have b2 : |(1 - v) * (l (t k) - l s)| ≤ (1 - v) * (ϑ / 4) := by
      rw [abs_mul, abs_of_nonneg hw]; gcongr
    have b3 : |v * (ϑ / 4 * r (k + 1) - l (t (k + 1)))| ≤ v * (ϑ / 8) := by
      rw [abs_mul, abs_of_nonneg hv0]; gcongr
    have b4 : |v * (l (t (k + 1)) - l s)| ≤ v * (ϑ / 4) := by
      rw [abs_mul, abs_of_nonneg hv0]; gcongr
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    nlinarith

/-- **Lemma 5.2, counting part.** For fixed `ω, ϑ, ρ` with `4 n ω log 5 ≤ ρ ϑ` there are, for
every horizon `T`, at most `C e^{ρT}` tuples of continuous curves with right derivatives of
modulus at most `3`, such that each tuple `χ_i s + l_i(s)` with `|l_i(s₀)| ≤ L₀` and `l_i`
`ω`-Lipschitz on `[s₀,∞)` is within `ϑ` of one of them on `[s₀, s₀+T]`. -/
theorem exists_codes (n : ℕ) {ω ϑ ρ L₀ : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) (hϑ : 0 < ϑ)
    (hρ : 4 * n * ω * Real.log 5 ≤ ρ * ϑ) {χ : Fin n → ℝ} (hχ : ∀ i, χ i ∈ Icc (0:ℝ) 1)
    (s₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, ∃ 𝒞 : Finset (Fin n → ℝ → ℝ), (𝒞.card : ℝ) ≤ C * Real.exp (ρ * T) ∧
      (∀ lam ∈ 𝒞, ∀ i, Continuous (lam i) ∧ ∀ s ∈ Ico s₀ (s₀ + T), ∃ d : ℝ, |d| ≤ 3 ∧
        HasDerivWithinAt (lam i) d (Ici s) s) ∧
      ∀ l : Fin n → ℝ → ℝ, (∀ i, |l i s₀| ≤ L₀) →
        (∀ i, ∀ s ≥ s₀, ∀ s' ≥ s₀, |l i s - l i s'| ≤ ω * |s - s'|) →
        ∃ lam ∈ 𝒞, ∀ i, ∀ s ∈ Icc s₀ (s₀ + T), |lam i s - (χ i * s + l i s)| ≤ ϑ := by
  classical
  obtain ⟨h, hh, hωh, hTh⟩ : ∃ h : ℝ, 0 < h ∧ ω * h = ϑ / 4 ∧ ∀ T : ℝ, T / h = 4 * ω * T / ϑ :=
    ⟨ϑ / (4 * ω), by positivity, by field_simp, fun T => by field_simp⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = ⌈4 * L₀ / ϑ + 1⌉ := ⟨_, rfl⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, N₀ = (Finset.Icc (-R) R).card := ⟨_, rfl⟩
  refine ⟨((N₀ + 1 : ℕ) : ℝ) ^ n * 5 ^ (2 * n), by positivity, fun T => ?_⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈(T : ℝ) / h⌉₊ + 1 := ⟨_, rfl⟩
  -- codes: first value and increments
  let codes : Finset (Fin n → ℤ × (Fin K → ℤ)) :=
    Fintype.piFinset fun _ => (Finset.Icc (-R) R) ×ˢ (Fintype.piFinset fun _ => Finset.Icc (-2) 2)
  let dd : (Fin K → ℤ) → ℕ → ℝ := fun d j => if hj : j < K then (d ⟨j, hj⟩ : ℝ) else 0
  let curve : (Fin n → ℤ × (Fin K → ℤ)) → Fin n → ℝ → ℝ := fun c i =>
    codeCurve (χ i) ϑ h s₀ K ((c i).1 : ℝ) (dd (c i).2)
  have hu : ∀ s ∈ Icc s₀ (s₀ + T), 0 ≤ (s - s₀) / h ∧ (s - s₀) / h < K := by
    intro s hs
    refine ⟨div_nonneg (by linarith [hs.1]) hh.le, ?_⟩
    have h1 : (s - s₀) / h ≤ T / h := div_le_div_of_nonneg_right (by linarith [hs.2]) hh.le
    have h2 : (T : ℝ) / h ≤ ⌈(T : ℝ) / h⌉₊ := Nat.le_ceil _
    rw [hK]; push_cast; linarith
  refine ⟨codes.image curve, ?_, ?_, ?_⟩
  · -- the count
    have h1 : ((codes.image curve).card : ℝ) ≤ codes.card := by exact_mod_cast Finset.card_image_le
    have h2 : codes.card = (N₀ * 5 ^ K) ^ n := by
      simp only [codes, Fintype.card_piFinset, Finset.card_product, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← hN₀]
      rfl
    have h3 : (K : ℝ) ≤ 4 * ω * T / ϑ + 2 := by
      have h4 : (⌈(T : ℝ) / h⌉₊ : ℝ) < T / h + 1 := Nat.ceil_lt_add_one (by positivity)
      rw [hTh] at h4
      rw [hK]; push_cast; rw [hTh]; linarith
    have h6 : ((5 : ℝ) ^ K) ^ n ≤ 5 ^ (2 * n) * Real.exp (ρ * T) := by
      have h7 : ((5:ℝ) ^ K) ^ n = Real.exp (Real.log 5 * (K * n)) := by
        rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        push_cast; ring_nf
      have h8 : ((5:ℝ) ^ (2 * n)) = Real.exp (Real.log 5 * (2 * n)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        push_cast; ring_nf
      rw [h7, h8, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have h9 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      have h10 : Real.log 5 * (K * n) ≤ Real.log 5 * ((4 * ω * T / ϑ + 2) * n) := by gcongr
      have h11 : Real.log 5 * (4 * ω * T / ϑ * n) ≤ ρ * T := by
        have h12 : Real.log 5 * (4 * ω * T / ϑ * n) = 4 * n * ω * Real.log 5 / ϑ * T := by ring
        rw [h12]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hϑ).2 hρ) (Nat.cast_nonneg T)
      nlinarith
    calc ((codes.image curve).card : ℝ) ≤ codes.card := h1
      _ = (N₀ : ℝ) ^ n * ((5:ℝ) ^ K) ^ n := by rw [h2]; push_cast; rw [mul_pow]
      _ ≤ ((N₀ + 1 : ℕ) : ℝ) ^ n * (5 ^ (2 * n) * Real.exp (ρ * T)) := by
          have h13 : (N₀ : ℝ) ^ n ≤ ((N₀ + 1 : ℕ) : ℝ) ^ n := by
            apply pow_le_pow_left₀ (Nat.cast_nonneg _); push_cast; linarith
          exact mul_le_mul h13 h6 (by positivity) (by positivity)
      _ = _ := by ring
  · -- regularity and slopes
    intro lam hlam i
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hlam
    have hci := Fintype.mem_piFinset.1 hc i
    have hd : ∀ j, |dd (c i).2 j| ≤ 2 := fun j => by
      simp only [dd]
      split_ifs with hj
      · have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hci).2 ⟨j, hj⟩)
        rw [abs_le]
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      · simp
    refine ⟨continuous_codeCurve _ _ _ _ _ _ _, fun s hs => ?_⟩
    obtain ⟨hu0, huK⟩ := hu s ⟨hs.1, hs.2.le⟩
    exact codeCurve_deriv (hχ i) hω hω1 hh hωh hd hu0 huK
  · -- approximation
    intro l hl0 hlL
    choose r hr0 hrstep hrapp using fun i => exists_rounding hω hϑ hh hωh (hl0 i) (hlL i)
    refine ⟨curve fun i => (r i 0, fun j => r i (j + 1) - r i j),
      Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => Finset.mem_product.2
        ⟨?_, Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 (abs_le.1 (hrstep i j))⟩), fun i s hs => ?_⟩
    · have h7 : |(r i 0 : ℝ)| ≤ R := (hr0 i).trans (hR ▸ Int.le_ceil _)
      have h8 : |r i 0| ≤ R := by exact_mod_cast h7
      exact Finset.mem_Icc.2 (abs_le.1 h8)
    · refine hrapp i K _ (fun j hj => ?_) (χ i) s hs.1 (hu s hs).2
      simp only [dd, hj, dite_true]; push_cast; ring

end LinearFlow
