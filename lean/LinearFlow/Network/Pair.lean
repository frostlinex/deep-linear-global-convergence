module

public import LinearFlow.Network.Critical
public import LinearFlow.Network.Smooth
public import LinearFlow.Network.FNorm

/-!
# Neutral factors (Lemmas 9.2 and 9.3)

Suppose that `q D²F(W(t)) ≥ -o(1)` along a curve `W(t)` that converges to a point at which the
interior product vanishes. Testing this with directions in two layers gives `q |Θ_k|² → 0` for the
interior products `Θ_k`.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ} {N p : ℕ} {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d N)) (Fin p) ℝ}

theorem norm_vec_one {l : ℕ} (hl : l < N) (M : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) :
    ‖vec N (one l M)‖ = fn M := by
  rw [fn, ← norm_vec_one_sq hl, Real.sqrt_sq (norm_nonneg _)]

/-- The second variation tested with two matrix units. -/
theorem pair_ineq {W : Point (nPar d N)} {κ : Matrix (Fin p) (Fin (d N)) ℝ}
    (hκ : κ * pre X (fac W) N * κ = κ) {q ε K : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (hlow : ∀ ξ, -(ε * ‖ξ‖ ^ 2) ≤ q * ⟪fderiv ℝ (gradient (loss X Y)) W ξ, ξ⟫)
    (hK : ∀ i ≤ N, fn (prj X N (fac W) κ i) ≤ K) {k l : ℕ} (hkl : k < l) (hl : l < N)
    {i₀ : ℕ} (hi₀ : i₀ ≤ N)
    (a : Fin (d (l + 1))) (y : Fin (d l)) (x : Fin (d (k + 1))) (s : Fin (d k)) (σ σ' : ℝ)
    {α α' ω β : ℝ} (hα : fn (rsuf X N (fac W) κ (l + 1)) * fn (rpre X N (fac W) κ l) ≤ α)
    (hα' : fn (rsuf X N (fac W) κ (k + 1)) * fn (rpre X N (fac W) κ k) ≤ α')
    (hω : fn (rsuf X N (fac W) κ i₀) * fn (rpre X N (fac W) κ i₀) ≤ ω)
    (hβ : fn (rsuf X N (fac W) κ (l + 1)) * fn (rseg X N (fac W) κ (k + 1) l) *
      fn (rpre X N (fac W) κ k) ≤ β) :
    2 * q * (σ * σ') * (rseg X N (fac W) κ (k + 1) l y x * ((Pi.single a 1 : Fin (d (l + 1)) → ℝ) ⬝ᵥ
      ((rsuf X N (fac W) κ (l + 1))ᵀ * rtar X N Y (fac W) κ * (rpre X N (fac W) κ k)ᵀ) *ᵥ
        Pi.single s 1)) ≤
      q * ((|σ| * α + |σ'| * α') ^ 2 + 2 * |σ * σ'| * (ω * β)) + ε * ((|σ| + |σ'|) * K ^ 2) ^ 2 := by
  have hK0 : 0 ≤ K := (fn_nonneg _).trans (hK 0 (Nat.zero_le N))
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ,
    E = vecMulVec (Pi.single a 1) (Pi.single y 1) := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E' : Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ,
    E' = vecMulVec (Pi.single x 1) (Pi.single s 1) := ⟨_, rfl⟩
  have hEn : fn E = 1 := by rw [hE, fn_unit]
  have hEn' : fn E' = 1 := by rw [hE', fn_unit]
  have h := hlow (vec N (one l (prj X N (fac W) κ (l + 1) * (σ • E) * prj X N (fac W) κ l) +
    one k (prj X N (fac W) κ (k + 1) * (σ' • E') * prj X N (fac W) κ k)))
  rw [hessian_loss W hkl hl, sv, var1_frame, var2_frame, sub_target hκ hi₀, ip_sub_left] at h
  -- the norm of the direction
  have h1 : ‖vec N (one l (prj X N (fac W) κ (l + 1) * (σ • E) * prj X N (fac W) κ l) +
      one k (prj X N (fac W) κ (k + 1) * (σ' • E') * prj X N (fac W) κ k))‖ ≤ (|σ| + |σ'|) * K ^ 2 := by
    rw [vec_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_vec_one hl, norm_vec_one (hkl.trans hl)]
    have e1 : fn (prj X N (fac W) κ (l + 1) * (σ • E) * prj X N (fac W) κ l) ≤ K * |σ| * K :=
      fn_mul_le_of_le (fn_mul_le_of_le (hK _ hl) (by rw [fn_smul, hEn, mul_one])) (hK _ hl.le)
    have e2 : fn (prj X N (fac W) κ (k + 1) * (σ' • E') * prj X N (fac W) κ k) ≤ K * |σ'| * K :=
      fn_mul_le_of_le (fn_mul_le_of_le (hK _ (hkl.trans hl)) (by rw [fn_smul, hEn', mul_one]))
        (hK _ (hkl.trans hl).le)
    calc _ ≤ K * |σ| * K + K * |σ'| * K := add_le_add e1 e2
      _ = _ := by ring
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  -- the square
  have h3 : ip (rsuf X N (fac W) κ (l + 1) * (σ • E) * rpre X N (fac W) κ l +
      rsuf X N (fac W) κ (k + 1) * (σ' • E') * rpre X N (fac W) κ k)
      (rsuf X N (fac W) κ (l + 1) * (σ • E) * rpre X N (fac W) κ l +
      rsuf X N (fac W) κ (k + 1) * (σ' • E') * rpre X N (fac W) κ k) ≤ (|σ| * α + |σ'| * α') ^ 2 := by
    rw [← fn_sq]
    refine pow_le_pow_left₀ (fn_nonneg _) ((fn_add_le _ _).trans (add_le_add ?_ ?_)) 2
    · calc _ ≤ fn (rsuf X N (fac W) κ (l + 1)) * |σ| * fn (rpre X N (fac W) κ l) :=
            fn_mul_le_of_le (fn_mul_le_of_le le_rfl (by rw [fn_smul, hEn, mul_one])) le_rfl
        _ = |σ| * (fn (rsuf X N (fac W) κ (l + 1)) * fn (rpre X N (fac W) κ l)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hα (abs_nonneg _)
    · calc _ ≤ fn (rsuf X N (fac W) κ (k + 1)) * |σ'| * fn (rpre X N (fac W) κ k) :=
            fn_mul_le_of_le (fn_mul_le_of_le le_rfl (by rw [fn_smul, hEn', mul_one])) le_rfl
        _ = |σ'| * (fn (rsuf X N (fac W) κ (k + 1)) * fn (rpre X N (fac W) κ k)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hα' (abs_nonneg _)
  -- the mixed terms
  have h4 : rsuf X N (fac W) κ (l + 1) * (σ • E) * rseg X N (fac W) κ (k + 1) l * (σ' • E') *
      rpre X N (fac W) κ k = (σ * σ') • (rsuf X N (fac W) κ (l + 1) * E * rseg X N (fac W) κ (k + 1) l *
        E' * rpre X N (fac W) κ k) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]
  have h5 : ip (rtar X N Y (fac W) κ) (rsuf X N (fac W) κ (l + 1) * E * rseg X N (fac W) κ (k + 1) l *
        E' * rpre X N (fac W) κ k) = rseg X N (fac W) κ (k + 1) l y x *
      ((Pi.single a 1 : Fin (d (l + 1)) → ℝ) ⬝ᵥ ((rsuf X N (fac W) κ (l + 1))ᵀ * rtar X N Y (fac W) κ *
        (rpre X N (fac W) κ k)ᵀ) *ᵥ Pi.single s 1) := by
    rw [hE, hE', ip_two, mulVec_single_one, single_one_dotProduct]; rfl
  have h6 : |ip (rsuf X N (fac W) κ i₀ * rpre X N (fac W) κ i₀) (rsuf X N (fac W) κ (l + 1) * E *
      rseg X N (fac W) κ (k + 1) l * E' * rpre X N (fac W) κ k)| ≤ ω * β := by
    refine (abs_ip_le _ _).trans (mul_le_mul ((fn_mul_le _ _).trans hω) ?_ (fn_nonneg _)
      ((mul_nonneg (fn_nonneg _) (fn_nonneg _)).trans hω))
    calc _ ≤ fn (rsuf X N (fac W) κ (l + 1)) * 1 * fn (rseg X N (fac W) κ (k + 1) l) * 1 *
          fn (rpre X N (fac W) κ k) :=
            fn_mul_le_of_le (fn_mul_le_of_le (fn_mul_le_of_le (fn_mul_le_of_le le_rfl hEn.le) le_rfl)
              hEn'.le) le_rfl
      _ = _ := by ring
      _ ≤ β := hβ
  rw [h4, ip_smul_right, ip_smul_right, h5] at h
  have h7 : σ * σ' * ip (rsuf X N (fac W) κ i₀ * rpre X N (fac W) κ i₀) (rsuf X N (fac W) κ (l + 1) * E *
      rseg X N (fac W) κ (k + 1) l * E' * rpre X N (fac W) κ k) ≤ |σ * σ'| * (ω * β) := by
    calc _ ≤ |σ * σ' * ip (rsuf X N (fac W) κ i₀ * rpre X N (fac W) κ i₀) (rsuf X N (fac W) κ (l + 1) * E *
          rseg X N (fac W) κ (k + 1) l * E' * rpre X N (fac W) κ k)| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
  have h8 := mul_le_mul_of_nonneg_left h2 hε
  have h9 := mul_le_mul_of_nonneg_left h3 hq
  have h10 := mul_le_mul_of_nonneg_left h7 hq
  linarith

/-- The absorption argument in Lemmas 9.2 and 9.3. -/
theorem absorb {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {q ε θ θ₀ g : ℝ → ℝ}
    {m : ℝ → Matrix ι₁ ι₂ ℝ} {K gs : ℝ} (hq : ∀ᶠ t in atTop, 0 ≤ q t) (hε0 : ∀ t, 0 ≤ ε t)
    (hε : Tendsto ε atTop (𝓝 0)) (hθ₀ : Tendsto θ₀ atTop (𝓝 0)) (hθ : ∀ t, 0 ≤ θ t)
    (hθK : ∀ᶠ t in atTop, θ t ≤ K) (hg : Tendsto g atTop (𝓝 gs)) (hgs : gs ≠ 0)
    (hm : ∀ t, θ t ≤ ∑ z : ι₁ × ι₂, |m t z.1 z.2|)
    (h : ∀ M : ℝ, 0 ≤ M → ∀ᶠ t in atTop, ∀ y x, 2 * q t * (M * θ t) * (|m t y x| * |g t|) ≤
      q t * (K ^ 4 * θ t ^ 2 * ((M * θ₀ t + 1) ^ 2 + 2 * M * θ₀ t)) + ε t * (K ^ 4 * (M * θ t + 1) ^ 2)) :
    Tendsto (fun t => q t * θ t ^ 2) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Fintype.card (ι₁ × ι₂) : ℝ) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hgs' : 0 < |gs| := abs_pos.2 hgs
  have hK4 : 0 ≤ c * K ^ 4 := by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (c * K ^ 4 + 1) / |gs| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hMg : M * |gs| = c * K ^ 4 + 1 := by rw [hM]; field_simp
  have hlim : Tendsto (fun t => 2 * M * |g t| - c * K ^ 4 * ((M * θ₀ t + 1) ^ 2 + 2 * M * θ₀ t)) atTop
      (𝓝 (2 * M * |gs| - c * K ^ 4 * ((M * 0 + 1) ^ 2 + 2 * M * 0))) :=
    (hg.abs.const_mul (2 * M)).sub ((((hθ₀.const_mul M).add_const 1).pow 2 |>.add
      (hθ₀.const_mul (2 * M))).const_mul (c * K ^ 4))
  have hval : 1 < 2 * M * |gs| - c * K ^ 4 * ((M * 0 + 1) ^ 2 + 2 * M * 0) := by
    have : 2 * M * |gs| = 2 * (c * K ^ 4 + 1) := by rw [← hMg]; ring
    rw [this]; linarith
  have hupper : ∀ᶠ t in atTop, q t * θ t ^ 2 ≤ c * K ^ 4 * (M * K + 1) ^ 2 * ε t := by
    filter_upwards [hq, hθK, h M hM0, hlim.eventually_const_lt hval] with t h1 h2 h3 h4
    have h5 : 2 * q t * (M * θ t) * (θ t * |g t|) ≤
        c * (q t * (K ^ 4 * θ t ^ 2 * ((M * θ₀ t + 1) ^ 2 + 2 * M * θ₀ t)) +
          ε t * (K ^ 4 * (M * θ t + 1) ^ 2)) := by
      calc 2 * q t * (M * θ t) * (θ t * |g t|)
          ≤ 2 * q t * (M * θ t) * ((∑ z : ι₁ × ι₂, |m t z.1 z.2|) * |g t|) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hm t) (abs_nonneg _)) ?_
            exact mul_nonneg (mul_nonneg two_pos.le h1) (mul_nonneg hM0 (hθ t))
        _ = ∑ z : ι₁ × ι₂, 2 * q t * (M * θ t) * (|m t z.1 z.2| * |g t|) := by
            rw [Finset.sum_mul, Finset.mul_sum]
        _ ≤ ∑ _z : ι₁ × ι₂, (q t * (K ^ 4 * θ t ^ 2 * ((M * θ₀ t + 1) ^ 2 + 2 * M * θ₀ t)) +
            ε t * (K ^ 4 * (M * θ t + 1) ^ 2)) := Finset.sum_le_sum fun z _ => h3 z.1 z.2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    have h6 : q t * θ t ^ 2 * (2 * M * |g t| - c * K ^ 4 * ((M * θ₀ t + 1) ^ 2 + 2 * M * θ₀ t)) ≤
        c * K ^ 4 * (M * θ t + 1) ^ 2 * ε t := by linarith
    have h7 : q t * θ t ^ 2 * 1 ≤
        q t * θ t ^ 2 * (2 * M * |g t| - c * K ^ 4 * ((M * θ₀ t + 1) ^ 2 + 2 * M * θ₀ t)) :=
      mul_le_mul_of_nonneg_left h4.le (mul_nonneg h1 (sq_nonneg _))
    have h8 : c * K ^ 4 * (M * θ t + 1) ^ 2 * ε t ≤ c * K ^ 4 * (M * K + 1) ^ 2 * ε t := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK4) (hε0 t)
      have := mul_le_mul_of_nonneg_left h2 hM0
      exact pow_le_pow_left₀ (by have := mul_nonneg hM0 (hθ t); linarith) (by linarith) 2
    linarith
  refine squeeze_zero' ?_ hupper (by simpa using hε.const_mul (c * K ^ 4 * (M * K + 1) ^ 2))
  filter_upwards [hq] with t h1 using mul_nonneg h1 (sq_nonneg _)

end LinearFlow
