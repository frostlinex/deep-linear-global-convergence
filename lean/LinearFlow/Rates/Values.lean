module

public import LinearFlow.Rates.Core

/-!
# The critical value estimate for symmetric matrices
-/

@[expose] public section


open Matrix

noncomputable section
namespace LinearFlow

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exists_root {y : ℝ} (hy : 0 ≤ y) {k : ℕ} (hk : k ≠ 0) : ∃ c : ℝ, 0 ≤ c ∧ c ^ k = y :=
  ⟨y ^ ((k : ℝ)⁻¹), Real.rpow_nonneg hy _, Real.rpow_inv_natCast_pow hy hk⟩

/-- From `|Q^(2L+1)| ≤ C g^(L+1)` with `g = u^(2L+1)` to `|Q| ≤ C' u^(L+1)`. -/
theorem size_of_pow {Q : Matrix n n ℝ} (hQ : Qᵀ = Q) {L : ℕ} {C u : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u)
    (h : fn (Q * (Q * Q) ^ L) ≤ C * (u ^ (2 * L + 1)) ^ (L + 1)) :
    fn Q ≤ max 1 (((Fintype.card n : ℝ) ^ 2) ^ (L + 1) * C) * u ^ (L + 1) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card n := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂ : ℝ, κ₂ = max 1 ((m ^ 2) ^ (L + 1) * C) := ⟨_, rfl⟩
  have hκ₂1 : 1 ≤ κ₂ := hκ₂ ▸ le_max_left _ _
  rw [← hκ₂]
  obtain ⟨g, hg⟩ : ∃ g, g = u ^ (2 * L + 1) := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := hg ▸ pow_nonneg hu _
  rw [← hg] at h
  have hgu : g ^ (L + 1) = (u ^ (L + 1)) ^ (2 * L + 1) := by rw [hg, ← pow_mul, ← pow_mul, mul_comm]
  obtain ⟨b, hb⟩ : ∃ b, b = fn Q := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hb ▸ fn_nonneg _
  have hbt : b ^ 2 = (Q * Q).trace := by rw [hb, fn_sq, ip_eq_trace, hQ]
  rw [← hb]
  rcases hb0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  obtain ⟨c, hc0, hc⟩ := exists_root (y := b * (C * g ^ (L + 1)))
    (mul_nonneg hb0 (mul_nonneg hC (pow_nonneg hg0 _))) (Nat.succ_ne_zero L)
  have e1 : fn ((Q * Q) ^ (L + 1)) ≤ c ^ (L + 1) := by
    have e2 : (Q * Q) ^ (L + 1) = Q * (Q * (Q * Q) ^ L) := by
      rw [pow_succ', Matrix.mul_assoc]
    rw [e2, hc]
    exact fn_mul_le_of_le hb.ge h
  have e3 := abs_trace_le_of_pow _ (Nat.succ_ne_zero L) hc0 e1
  rw [← hbt, abs_of_nonneg (sq_nonneg b), ← hm] at e3
  have e4 : (b ^ 2) ^ (L + 1) ≤ (m ^ 2 * c) ^ (L + 1) := pow_le_pow_left₀ (sq_nonneg b) e3 _
  rw [mul_pow, hc] at e4
  have e5 : b ^ (2 * L + 1) * b ≤ (m ^ 2) ^ (L + 1) * C * g ^ (L + 1) * b := by
    calc b ^ (2 * L + 1) * b = (b ^ 2) ^ (L + 1) := by rw [← pow_mul, ← pow_succ]; congr 1
      _ ≤ _ := e4
      _ = _ := by ring
  have e6 := le_of_mul_le_mul_right e5 hpos
  have e7 : b ^ (2 * L + 1) ≤ (κ₂ * u ^ (L + 1)) ^ (2 * L + 1) := by
    refine e6.trans ?_
    rw [mul_pow, ← hgu]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hg0 _)
    exact (hκ₂ ▸ le_max_right _ _ : (m ^ 2) ^ (L + 1) * C ≤ κ₂).trans
      (le_self_pow₀ hκ₂1 (Nat.succ_ne_zero _))
  exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero _) (by positivity) e7

/-- From `|R (Q R)^L| ≤ C g^(L+1)` and `|Q| ≤ κ u^(L+1)` to a bound for `tr(Q R)`. -/
theorem trace_of_pow {Q R : Matrix n n ℝ} {L : ℕ} {C κ₂ u : ℝ} (hu : 0 ≤ u)
    (hQ : fn Q ≤ κ₂ * u ^ (L + 1)) (h : fn (R * (Q * R) ^ L) ≤ C * (u ^ (2 * L + 1)) ^ (L + 1)) :
    |(Q * R).trace| ≤ (Fintype.card n : ℝ) ^ 2 * max 1 (κ₂ * C) * u ^ (2 * L + 2) := by
  rw [mul_assoc ((Fintype.card n : ℝ) ^ 2)]
  obtain ⟨κ₃, hκ₃⟩ : ∃ κ₃ : ℝ, κ₃ = max 1 (κ₂ * C) := ⟨_, rfl⟩
  have hκ₃1 : 1 ≤ κ₃ := hκ₃ ▸ le_max_left _ _
  rw [← hκ₃]
  refine abs_trace_le_of_pow _ (Nat.succ_ne_zero L) (by positivity) ?_
  have e2 : (Q * R) ^ (L + 1) = Q * (R * (Q * R) ^ L) := by rw [pow_succ', Matrix.mul_assoc]
  rw [e2]
  refine (fn_mul_le_of_le hQ h).trans ?_
  have e3 : κ₂ * u ^ (L + 1) * (C * (u ^ (2 * L + 1)) ^ (L + 1)) = κ₂ * C * (u ^ (2 * L + 2)) ^ (L + 1) := by
    rw [← pow_mul, ← pow_mul]
    have : u ^ (L + 1) * u ^ ((2 * L + 1) * (L + 1)) = u ^ ((2 * L + 2) * (L + 1)) := by
      rw [← pow_add]; congr 1; ring
    rw [← this]; ring
  rw [e3, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (hκ₃ ▸ le_max_right _ _ : κ₂ * C ≤ κ₃).trans (le_self_pow₀ hκ₃1 (Nat.succ_ne_zero _))

theorem final_combination {e m p f q b2 ν C₃ C₅ κ₂ κ₃ w : ℝ} (hid : e = 1 / 2 * m - 1 / 2 * p + 1 / 2 * f +
      q - 1 / 2 * b2) (hp : |p - ν| ≤ C₅ * w) (hf0 : 0 ≤ f) (hf : f ≤ C₃ * w) (hq : |q| ≤ κ₃ * w) (hb0 : 0 ≤ b2)
    (hb : b2 ≤ κ₂ * w) : |e - (1 / 2 * m - 1 / 2 * ν)| ≤ (1 / 2 * C₅ + 1 / 2 * C₃ + κ₃ + 1 / 2 * κ₂) * w := by
  rw [abs_le] at hp hq ⊢
  constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]

/-- The estimate for one matrix `T` with a spectral cut `P`. -/
theorem estimate_of_cut {M T P : Matrix n n ℝ} (hM : Mᵀ = M) (hT : Tᵀ = T) (hPt : Pᵀ = P) (hPP : P * P = P)
    (hTP : T * P = P * T) {L : ℕ} {C₁ C₂ C₃ C₅ κ₂ κ₃ u ν : ℝ} (hC₁ : 0 ≤ C₁) (hC₅ : 0 ≤ C₅)
    (hκ₂ : κ₂ = max 1 (((Fintype.card n : ℝ) ^ 2) ^ (L + 1) * C₁))
    (hκ₃ : κ₃ = (Fintype.card n : ℝ) ^ 2 * max 1 (κ₂ * C₂)) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (k₁ : fn (T * (1 - P) * (T * (1 - P) * (T * (1 - P))) ^ L) ≤ C₁ * (u ^ (2 * L + 1)) ^ (L + 1))
    (k₂ : fn ((1 - P) * (T - M) * (1 - P) * (T * (1 - P) * ((1 - P) * (T - M) * (1 - P))) ^ L) ≤
      C₂ * (u ^ (2 * L + 1)) ^ (L + 1))
    (k₃ : fn ((T - M) * P) ≤ C₃ * u ^ (2 * L + 1))
    (k₅ : |(M * M * P).trace - ν| ≤ C₅ * (u ^ (2 * L + 1)) ^ 2) :
    |1 / 2 * ip (T - M) (T - M) - (1 / 2 * ip M M - 1 / 2 * ν)| ≤
      (1 / 2 * C₅ + 1 / 2 * C₃ ^ 2 + κ₃ + 1 / 2 * κ₂ ^ 2) * u ^ (2 * L + 2) := by
  have hQs : (T * (1 - P))ᵀ = T * (1 - P) := by
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hT, hPt, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hTP]
  have hbu := size_of_pow hQs hC₁ hu0 k₁
  rw [← hκ₂] at hbu
  have htr := trace_of_pow hu0 hbu k₂
  rw [← hκ₃] at htr
  have hg2 : (u ^ (2 * L + 1)) ^ 2 ≤ u ^ (2 * L + 2) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hu0 hu1 (by omega)
  have hbt : (T * (1 - P) * (T * (1 - P))).trace = fn (T * (1 - P)) ^ 2 := by
    rw [fn_sq, ip_eq_trace, hQs]
  have q₁ : |(M * M * P).trace - ν| ≤ C₅ * u ^ (2 * L + 2) :=
    k₅.trans (mul_le_mul_of_nonneg_left hg2 hC₅)
  have q₂ : ip ((T - M) * P) ((T - M) * P) ≤ C₃ ^ 2 * u ^ (2 * L + 2) := by
    rw [← fn_sq]
    calc fn ((T - M) * P) ^ 2 ≤ (C₃ * u ^ (2 * L + 1)) ^ 2 := pow_le_pow_left₀ (fn_nonneg _) k₃ 2
      _ = C₃ ^ 2 * (u ^ (2 * L + 1)) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg2 (sq_nonneg _)
  have q₃ : 0 ≤ (T * (1 - P) * (T * (1 - P))).trace := by rw [hbt]; exact sq_nonneg _
  have q₄ : (T * (1 - P) * (T * (1 - P))).trace ≤ κ₂ ^ 2 * u ^ (2 * L + 2) := by
    rw [hbt]
    calc fn (T * (1 - P)) ^ 2 ≤ (κ₂ * u ^ (L + 1)) ^ 2 := pow_le_pow_left₀ (fn_nonneg _) hbu 2
      _ = _ := by rw [mul_pow, ← pow_mul]; congr 2; ring
  exact final_combination (half_norm_identity hT hM hPt hPP hTP) q₁ (ip_self_nonneg _) q₂ htr q₃ q₄

/-- **Critical value estimate.** Let `M` be symmetric. If `T` is symmetric and bounded and
satisfies the equations of a critical point up to `g = u^(2L+1)`, then `½|T - M|²` has distance at most
`C u^(2L+2)` from a finite set of values that depends only on `M`. -/
theorem critical_value_estimate {M : Matrix n n ℝ} (hM : Mᵀ = M) {L : ℕ} (hL : 1 ≤ L) (K : ℝ) :
    ∃ 𝒱 : Set ℝ, 𝒱.Finite ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Matrix n n ℝ, Tᵀ = T → fn T ≤ K →
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 → fn ((T - M) * T) ≤ u ^ (2 * L + 1) →
        fn ((T - M) * (T * (T - M)) ^ L) ≤ (u ^ (2 * L + 1)) ^ (L + 1) →
          ∃ ν ∈ 𝒱, |1 / 2 * ip (T - M) (T - M) - ν| ≤ C * u ^ (2 * L + 2) := by
  obtain ⟨Z, hZ, hMZ, hMZM⟩ := exists_symm_pinv hM
  obtain ⟨τ, hτ, hδ⟩ : ∃ τ : ℝ, 0 < τ ∧ fn Z * (Fintype.card n * τ) ≤ 1 / 2 := by
    have hZ0 := fn_nonneg Z
    refine ⟨(2 * ((Fintype.card n + 1 : ℝ) * (fn Z + 1)))⁻¹, by positivity, ?_⟩
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : (0:ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
    nlinarith
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = Fintype.card n * τ⁻¹ := ⟨_, rfl⟩
  obtain ⟨δ, hδ'⟩ : ∃ δ : ℝ, δ = Fintype.card n * τ := ⟨_, rfl⟩
  rw [← hδ'] at hδ
  obtain ⟨C₁, hC₁, H₁⟩ := bd_Q_pow (L := L) (K := K) (K' := K') hM hZ hMZ hMZM hδ hL
  obtain ⟨C₂, hC₂, H₂⟩ := bd_RA (L := L) (K := K) (K' := K') (δ := δ) hM
  obtain ⟨C₃, hC₃, H₃⟩ := bd_EP (M := M) (L := L) (K := K) (K' := K') (δ := δ)
  obtain ⟨C₄, hC₄, H₄⟩ := bd_PE (L := L) (K := K) (K' := K') (δ := δ) hM
  obtain ⟨𝒱₀, h𝒱₀, C₅, hC₅, H₅⟩ := exists_finite_traces hM
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂ : ℝ, κ₂ = max 1 (((Fintype.card n : ℝ) ^ 2) ^ (L + 1) * C₁) := ⟨_, rfl⟩
  obtain ⟨κ₃, hκ₃⟩ : ∃ κ₃ : ℝ, κ₃ = (Fintype.card n : ℝ) ^ 2 * max 1 (κ₂ * C₂) := ⟨_, rfl⟩
  have hκ₃0 : 0 ≤ κ₃ := by
    rw [hκ₃]; exact mul_nonneg (sq_nonneg _) (zero_le_one.trans (le_max_left _ _))
  have hC₅' : 0 ≤ C₅ * (C₃ + C₄) ^ 2 := mul_nonneg hC₅ (sq_nonneg _)
  refine ⟨(fun ν => 1 / 2 * ip M M - 1 / 2 * ν) '' 𝒱₀, h𝒱₀.image _,
    1 / 2 * (C₅ * (C₃ + C₄) ^ 2) + 1 / 2 * C₃ ^ 2 + κ₃ + 1 / 2 * κ₂ ^ 2, by positivity,
    fun T hT hTK u hu0 hu1 h1 h2 => ?_⟩
  obtain ⟨P, κ, hPt, hPP, hTP, hκT, hTκ, hκb, hsm⟩ := exists_cut hT hτ
  rw [← hK'] at hκb
  rw [← hδ'] at hsm
  have hx : Good M L K K' δ ⟨T, u ^ (2 * L + 1), P, κ⟩ :=
    ⟨hT, hTK, pow_nonneg hu0 _, pow_le_one₀ hu0 hu1, h1, h2, hPt, hPP, hTP, hκT, hTκ, hκb, hsm⟩
  have k₃ : fn ((T - M) * P) ≤ C₃ * u ^ (2 * L + 1) := H₃ ⟨T, u ^ (2 * L + 1), P, κ⟩ hx
  have k₄ : fn (P * (T - M)) ≤ C₄ * u ^ (2 * L + 1) := H₄ ⟨T, u ^ (2 * L + 1), P, κ⟩ hx
  obtain ⟨ν, hν, hν'⟩ := H₅ P hPt hPP ((C₃ + C₄) * u ^ (2 * L + 1)) (by
    rw [id_comm hTP, sub_eq_add_neg]
    refine (fn_add_le _ _).trans ?_
    rw [← neg_one_smul ℝ, fn_smul, abs_neg, abs_one, one_mul, add_mul, add_comm]
    exact add_le_add k₃ k₄)
  have k₅ : |(M * M * P).trace - ν| ≤ C₅ * (C₃ + C₄) ^ 2 * (u ^ (2 * L + 1)) ^ 2 :=
    hν'.trans (le_of_eq (by ring))
  exact ⟨1 / 2 * ip M M - 1 / 2 * ν, ⟨ν, hν, rfl⟩, estimate_of_cut hM hT hPt hPP hTP hC₁ hC₅' hκ₂ hκ₃ hu0 hu1
    (H₁ ⟨T, u ^ (2 * L + 1), P, κ⟩ hx) (H₂ ⟨T, u ^ (2 * L + 1), P, κ⟩ hx) k₃ k₅⟩

end LinearFlow
