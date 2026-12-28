module

public import LinearFlow.Network.Loss
public import LinearFlow.Network.FNorm
public import LinearFlow.Network.Critical
public import LinearFlow.Network.Smooth

/-!
# Boundedness (Section 7.1)

The matrices `A (i+1)ᵀ A (i+1) - A i (A i)ᵀ` are constant along the flow, also if `A 0` is
replaced by `A 0 P` with the orthogonal projection `P` onto the column space of `X`. The homogeneous
function `Phi` below is positive on the unit sphere, and this gives a bound for the factors.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

/-- The orthogonal projection onto the column space of `X`, in the form `X Z`. -/
theorem exists_column_projection {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) :
    ∃ Z : Matrix (Fin p) (Fin m) ℝ, (X * Z)ᵀ = X * Z ∧ X * Z * X = X := by
  obtain ⟨r, B, G, C, ι, rfl, hC, hι⟩ := exists_rank_factorization X
  have hdet : (Bᵀ * B).det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have h1 : B *ᵥ v = 0 := by
      have h2 : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hv0, zero_dotProduct]
      exact dotProduct_self_eq_zero.1 h2
    refine hv ?_
    calc v = (C * B) *ᵥ v := by rw [hC, one_mulVec]
      _ = 0 := by rw [← mulVec_mulVec, h1, mulVec_zero]
  have hinv : (Bᵀ * B)⁻¹ * (Bᵀ * B) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)
  have hP : B * G * (ι * (Bᵀ * B)⁻¹ * Bᵀ) = B * (Bᵀ * B)⁻¹ * Bᵀ := by
    calc B * G * (ι * (Bᵀ * B)⁻¹ * Bᵀ) = B * (G * ι) * (Bᵀ * B)⁻¹ * Bᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hι, Matrix.mul_one]
  refine ⟨ι * (Bᵀ * B)⁻¹ * Bᵀ, ?_, ?_⟩
  · rw [hP]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
      Matrix.mul_assoc]
  · rw [hP]
    calc B * (Bᵀ * B)⁻¹ * Bᵀ * (B * G) = B * ((Bᵀ * B)⁻¹ * (Bᵀ * B)) * G := by
          simp only [Matrix.mul_assoc]
      _ = B * G := by rw [hinv, Matrix.mul_one]

variable {d : ℕ → ℕ} {N p : ℕ}

/-- The matrices (7.1). -/
def inv (B : Chain d) (i : ℕ) : Matrix (Fin (d (i + 1))) (Fin (d (i + 1))) ℝ :=
  (B (i + 1))ᵀ * B (i + 1) - B i * (B i)ᵀ

theorem eq_zero_of_gram {a b : Type*} [Fintype a] [Fintype b] {M : Matrix a b ℝ} (h : Mᵀ * M = 0) :
    M = 0 := by
  refine ip_self_eq_zero ?_
  have h1 : ip M M = Matrix.trace (Mᵀ * M) := ip_eq_trace M M
  rw [h1, h, Matrix.trace_zero]

theorem eq_zero_of_gram' {a b : Type*} [Fintype a] [Fintype b] {M : Matrix a b ℝ} (h : M * Mᵀ = 0) :
    M = 0 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_zero]
  exact eq_zero_of_gram (by rwa [Matrix.transpose_transpose])

/-- A chain with vanishing invariants and vanishing product is zero. -/
theorem balanced_eq_zero (hN : 1 ≤ N) {B : Chain d} (hinv : ∀ i, i + 1 < N → inv B i = 0)
    (hprod : seg B 0 N = 0) : ∀ i < N, B i = 0 := by
  have hbal : ∀ i, i + 1 < N → (B (i + 1))ᵀ * B (i + 1) = B i * (B i)ᵀ := fun i hi =>
    sub_eq_zero.1 (hinv i hi)
  -- all partial products vanish
  have hdown : ∀ k, k < N → seg B 0 (N - k) = 0 := by
    intro k
    induction k with
    | zero => intro _; simpa using hprod
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      obtain ⟨j, hj⟩ : ∃ j, N - k = j + 1 + 1 := ⟨N - k - 2, by omega⟩
      have hj' : N - (k + 1) = j + 1 := by omega
      rw [hj, seg_succ B (Nat.zero_le _), seg_succ B (Nat.zero_le _)] at h1
      rw [hj', seg_succ B (Nat.zero_le _)]
      have h2 : B j * (B j)ᵀ * (B j * seg B 0 j) = 0 := by
        rw [← hbal j (by omega), Matrix.mul_assoc, h1, Matrix.mul_zero]
      have h3 : (B j)ᵀ * (B j * seg B 0 j) = 0 := by
        refine eq_zero_of_gram ?_
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
          ← Matrix.mul_assoc (B j) (B j)ᵀ, h2, Matrix.mul_zero]
      refine eq_zero_of_gram ?_
      rw [Matrix.transpose_mul, Matrix.mul_assoc, h3, Matrix.mul_zero]
  intro i
  induction i with
  | zero =>
    intro _
    have h1 := hdown (N - 1) (by omega)
    rw [show N - (N - 1) = 0 + 1 by omega, seg_succ B le_rfl, seg_self, Matrix.mul_one] at h1
    exact h1
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    refine eq_zero_of_gram ?_
    rw [hbal i hi, h1, Matrix.zero_mul]

/-- The homogeneous function used for the bound. -/
def Phi (N : ℕ) (B : Chain d) : ℝ :=
  ∑ i ∈ Finset.range (N - 1), ip (inv B i) (inv B i) + ip (seg B 0 N) (seg B 0 N)

theorem Phi_nonneg (B : Chain d) : 0 ≤ Phi N B :=
  add_nonneg (Finset.sum_nonneg fun _ _ => ip_self_nonneg _) (ip_self_nonneg _)

theorem Phi_pos (hN : 1 ≤ N) {W : Point (nPar d N)} (hW : W ≠ 0) : 0 < Phi N (fac W) := by
  refine lt_of_le_of_ne (Phi_nonneg _) fun h => hW ?_
  have h1 := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun i _ => ip_self_nonneg _)
    (ip_self_nonneg _)).1 h.symm
  have h2 := balanced_eq_zero hN (B := fac W) (fun i hi => ip_self_eq_zero
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => ip_self_nonneg _).1 h1.1 i
      (Finset.mem_range.2 (by omega)))) (ip_self_eq_zero h1.2)
  refine ext_idx fun i hi a b => ?_
  rw [← fac_apply W hi, h2 i hi]; rfl

theorem continuous_Phi : Continuous fun W : Point (nPar d N) => Phi N (fac W) := by
  have hP := polyClosed_continuous (n := nPar d N)
  have h1 : ∀ i, PolyClosed.Mat (fun f => Continuous f) fun W : Point (nPar d N) => inv (fac W) i :=
    fun i => hP.mat_sub (hP.mat_mul (PolyClosed.mat_transpose (hP.mat_fac _)) (hP.mat_fac _))
      (hP.mat_mul (hP.mat_fac _) (PolyClosed.mat_transpose (hP.mat_fac _)))
  exact (hP.sum _ fun i _ => hP.ip (h1 i) (h1 i)).add (hP.ip (hP.mat_seg 0 N) (hP.mat_seg 0 N))

theorem fac_smul (r : ℝ) (W : Point (nPar d N)) (i : ℕ) : fac (r • W) i = r • fac W i := by
  by_cases h : i < N
  · ext a b
    rw [fac_apply _ h, Matrix.smul_apply, fac_apply _ h]; rfl
  · simp [fac, h]

theorem seg_smul (r : ℝ) (W : Point (nPar d N)) (l : ℕ) :
    seg (fac (r • W)) 0 l = r ^ l • seg (fac W) 0 l := by
  induction l with
  | zero => rw [seg_self, seg_self, pow_zero, one_smul]
  | succ l ih =>
    rw [seg_succ _ (Nat.zero_le l), seg_succ _ (Nat.zero_le l), ih, fac_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, pow_succ, mul_comm]

/-- A bound for `Phi` bounds the factors. -/
theorem exists_bound_of_Phi (hN : 2 ≤ N) (C : ℝ) :
    ∃ ρ : ℝ, ∀ W : Point (nPar d N), Phi N (fac W) ≤ C → ‖W‖ ≤ ρ := by
  by_cases hne : (Metric.sphere (0 : Point (nPar d N)) 1).Nonempty
  swap
  · refine ⟨0, fun W _ => ?_⟩
    by_contra h
    push Not at h
    refine hne ⟨‖W‖⁻¹ • W, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']
  obtain ⟨ω₀, hω₀, hmin⟩ := (isCompact_sphere (0 : Point (nPar d N)) 1).exists_isMinOn hne
    continuous_Phi.continuousOn
  have hω₀' : ‖ω₀‖ = 1 := mem_sphere_zero_iff_norm.1 hω₀
  have hc : 0 < Phi N (fac ω₀) := Phi_pos (by omega) fun h => by simp [h] at hω₀'
  refine ⟨max 1 (C / Phi N (fac ω₀)), fun W hW => ?_⟩
  rcases le_or_gt ‖W‖ 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖W‖ := ⟨_, rfl⟩
  rw [← hρ] at h1 ⊢
  have hρ0 : 0 < ρ := by linarith
  have hsph : ρ⁻¹ • W ∈ Metric.sphere (0 : Point (nPar d N)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ0, ← hρ,
      inv_mul_cancel₀ hρ0.ne']
  have h2 : Phi N (fac ω₀) ≤ Phi N (fac (ρ⁻¹ • W)) := hmin hsph
  have hinv : ∀ i, inv (fac (ρ⁻¹ • W)) i = ρ⁻¹ ^ 2 • inv (fac W) i := by
    intro i
    simp only [inv, fac_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq,
      smul_sub]
  have h3 : Phi N (fac (ρ⁻¹ • W)) ≤ ρ⁻¹ * Phi N (fac W) := by
    have hr0 : 0 ≤ ρ⁻¹ := (inv_pos.2 hρ0).le
    have hr1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1.le
    rw [Phi, Phi, mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
    · rw [hinv, ip_smul_left, ip_smul_right, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (ip_self_nonneg _)
      calc ρ⁻¹ ^ 2 * ρ⁻¹ ^ 2 = ρ⁻¹ * ρ⁻¹ ^ 3 := by ring
        _ ≤ ρ⁻¹ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1) hr0
        _ = ρ⁻¹ := mul_one _
    · rw [seg_smul, ip_smul_left, ip_smul_right, ← mul_assoc, ← pow_add]
      refine mul_le_mul_of_nonneg_right ?_ (ip_self_nonneg _)
      calc ρ⁻¹ ^ (N + N) ≤ ρ⁻¹ ^ 1 := pow_le_pow_of_le_one hr0 hr1 (by omega)
        _ = ρ⁻¹ := pow_one _
  have h4 : Phi N (fac ω₀) ≤ ρ⁻¹ * C :=
    h2.trans (h3.trans (mul_le_mul_of_nonneg_left hW (inv_pos.2 hρ0).le))
  rw [le_div_iff₀ hc]
  calc ρ * Phi N (fac ω₀) ≤ ρ * (ρ⁻¹ * C) := mul_le_mul_of_nonneg_left h4 hρ0.le
    _ = C := by rw [← mul_assoc, mul_inv_cancel₀ hρ0.ne', one_mul]

/-! ### Conservation laws -/

/-- Entrywise derivative of a matrix-valued function on `[0,∞)`. -/
def MDeriv {a b : Type*} (M : ℝ → Matrix a b ℝ) (M' : Matrix a b ℝ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivWithinAt (fun t => M t i j) (M' i j) (Ici 0) t

theorem MDeriv.mul {a b c : Type*} [Fintype b] {M : ℝ → Matrix a b ℝ} {R : ℝ → Matrix b c ℝ}
    {M' : Matrix a b ℝ} {R' : Matrix b c ℝ} {t : ℝ} (h : MDeriv M M' t) (h' : MDeriv R R' t) :
    MDeriv (fun t => M t * R t) (M' * R t + M t * R') t := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun k _ => (h i k).mul (h' k j)

theorem MDeriv.sub {a b : Type*} {M R : ℝ → Matrix a b ℝ} {M' R' : Matrix a b ℝ} {t : ℝ}
    (h : MDeriv M M' t) (h' : MDeriv R R' t) : MDeriv (fun t => M t - R t) (M' - R') t :=
  fun i j => (h i j).sub (h' i j)

theorem MDeriv.transpose {a b : Type*} {M : ℝ → Matrix a b ℝ} {M' : Matrix a b ℝ} {t : ℝ}
    (h : MDeriv M M' t) : MDeriv (fun t => (M t)ᵀ) M'ᵀ t := fun i j => h j i

theorem MDeriv.const {a b : Type*} (M : Matrix a b ℝ) (t : ℝ) : MDeriv (fun _ => M) 0 t :=
  fun i j => hasDerivWithinAt_const t (Ici 0) (M i j)

/-- A matrix-valued function with derivative zero is constant. -/
theorem eq_of_mderiv_zero {a b : Type*} {M : ℝ → Matrix a b ℝ} (h : ∀ t, 0 ≤ t → MDeriv M 0 t) {t : ℝ}
    (ht : 0 ≤ t) : M t = M 0 := by
  ext i j
  refine constant_of_has_deriv_right_zero (f := fun t => M t i j) (a := 0) (b := t)
    (fun s hs => (h s hs.1 i j).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (h s hs.1 i j).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩

variable {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d N)) (Fin p) ℝ}

/-- The relation between consecutive partial gradients. -/
theorem gradFac_mul {A : Chain d} {i : ℕ} (hi : i + 1 < N) :
    gradFac X Y A i * (A i)ᵀ = (A (i + 1))ᵀ * gradFac X Y A (i + 1) := by
  rw [gradFac, gradFac, suf_first hi, pre_succ, Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- The chain with `A 0` replaced by `A 0 P`. -/
def hat (P : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) (A : Chain d) : Chain d :=
  Function.update A 0 (A 0 * P : Matrix (Fin (d (0 + 1))) (Fin (d 0)) ℝ)

theorem hat_zero (P : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) (A : Chain d) : hat P A 0 = A 0 * P :=
  Function.update_self (β := fun i => Matrix (Fin (d (i + 1))) (Fin (d i)) ℝ) 0 _ A

theorem hat_succ (P : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) (A : Chain d) (i : ℕ) : hat P A (i + 1) = A (i + 1) :=
  Function.update_of_ne (β := fun i => Matrix (Fin (d (i + 1))) (Fin (d i)) ℝ) (Nat.succ_ne_zero i) _ A

theorem seg_hat (P : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) (A : Chain d) (l : ℕ) :
    seg (hat P A) 0 (l + 1) = seg A 0 (l + 1) * P := by
  rw [seg_first _ (Nat.succ_pos l), seg_first A (Nat.succ_pos l), hat_zero, ← Matrix.mul_assoc]
  congr 2
  refine seg_congr (fun i h1 _ => ?_) (Nat.succ_le_succ (Nat.zero_le l))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact hat_succ P A j

/-- A flow `W' = -χ(W) ∇F(W)`. -/
structure IsSlowFlow (X : Matrix (Fin (d 0)) (Fin p) ℝ) (Y : Matrix (Fin (d N)) (Fin p) ℝ)
    (χ : Point (nPar d N) → ℝ) (x : ℝ → Point (nPar d N)) : Prop where
  nonneg : ∀ y, 0 ≤ χ y
  deriv : ∀ t, 0 ≤ t → HasDerivWithinAt x (-(χ (x t) • gradient (loss X Y) (x t))) (Ici 0) t

namespace IsSlowFlow
variable {χ : Point (nPar d N) → ℝ} {x : ℝ → Point (nPar d N)}

theorem mderiv (h : IsSlowFlow X Y χ x) {t : ℝ} (ht : 0 ≤ t) {i : ℕ} (hi : i < N) :
    MDeriv (fun t => fac (x t) i) (-χ (x t) • gradFac X Y (fac (x t)) i) t := by
  intro a b
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (idxEquiv d N ⟨⟨i, hi⟩, a, b⟩) :
    Point (nPar d N) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t (h.deriv t ht)
  have h2 : (EuclideanSpace.proj (𝕜 := ℝ) (idxEquiv d N ⟨⟨i, hi⟩, a, b⟩) : Point (nPar d N) →L[ℝ] ℝ)
      (-(χ (x t) • gradient (loss X Y) (x t))) = (-χ (x t) • gradFac X Y (fac (x t)) i) a b := by
    rw [gradient_loss]
    show (-(χ (x t) • vec N (gradFac X Y (fac (x t)))) : Point (nPar d N))
      (idxEquiv d N ⟨⟨i, hi⟩, a, b⟩) = _
    rw [PiLp.neg_apply, PiLp.smul_apply, vec_apply _ hi, Matrix.smul_apply]
    simp
  rw [h2] at h1
  refine h1.congr (fun s _ => ?_) ?_
  · exact fac_apply (x s) hi a b
  · exact fac_apply (x t) hi a b

variable {P : Matrix (Fin (d 0)) (Fin (d 0)) ℝ}

theorem gradFac_zero_mul (hPX : P * X = X) (hP : Pᵀ = P) (A : Chain d) :
    gradFac X Y A 0 * P = gradFac X Y A 0 := by
  rw [gradFac, Matrix.mul_assoc, pre_zero]
  congr 1
  rw [← hP, ← Matrix.transpose_mul, hPX]

/-- The part `A 0 (1 - P)` is constant. -/
theorem passive_const (h : IsSlowFlow X Y χ x) (hN : 0 < N) (hPX : P * X = X) (hP : Pᵀ = P) {t : ℝ}
    (ht : 0 ≤ t) : fac (x t) 0 * (1 - P) = fac (x 0) 0 * (1 - P) := by
  refine eq_of_mderiv_zero (M := fun t => fac (x t) 0 * (1 - P)) (fun s hs => ?_) ht
  have h1 := (h.mderiv hs hN).mul (MDeriv.const (1 - P) s)
  have h2 : -χ (x s) • gradFac X Y (fac (x s)) 0 * (1 - P) +
      fac (x s) 0 * (0 : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) = 0 := by
    rw [Matrix.mul_zero, add_zero, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
      gradFac_zero_mul hPX hP, sub_self, smul_zero]
  rwa [h2] at h1

/-- The invariants (7.1) are constant. -/
theorem inv_const (h : IsSlowFlow X Y χ x) (hPX : P * X = X) (hP : Pᵀ = P) {i : ℕ} (hi : i + 1 < N) {t : ℝ}
    (ht : 0 ≤ t) : inv (hat P (fac (x t))) i = inv (hat P (fac (x 0))) i := by
  refine eq_of_mderiv_zero (M := fun t => inv (hat P (fac (x t))) i) (fun s hs => ?_) ht
  have h1 := h.mderiv hs hi
  -- the derivative of the factor `i` of the modified chain
  obtain ⟨G, hG, hGm⟩ : ∃ G : Matrix (Fin (d (i + 1))) (Fin (d i)) ℝ,
      MDeriv (fun t => hat P (fac (x t)) i) (-χ (x s) • G) s ∧
      G * (hat P (fac (x s)) i)ᵀ = (fac (x s) (i + 1))ᵀ * gradFac X Y (fac (x s)) (i + 1) := by
    rcases i with - | i
    · refine ⟨gradFac X Y (fac (x s)) 0, ?_, ?_⟩
      · have h2 := (h.mderiv hs (by omega : 0 < N)).mul (MDeriv.const P s)
        rw [Matrix.mul_zero, add_zero, Matrix.smul_mul, gradFac_zero_mul hPX hP] at h2
        simp only [hat_zero]; exact h2
      · rw [hat_zero, Matrix.transpose_mul, hP, ← Matrix.mul_assoc, gradFac_zero_mul hPX hP,
          gradFac_mul hi]
    · refine ⟨gradFac X Y (fac (x s)) (i + 1), ?_, ?_⟩
      · simp only [hat_succ]; exact h.mderiv hs (by omega)
      · rw [hat_succ, gradFac_mul hi]
  have h2 : MDeriv (fun t => inv (hat P (fac (x t))) i)
      (((-χ (x s) • gradFac X Y (fac (x s)) (i + 1))ᵀ * fac (x s) (i + 1) +
        (fac (x s) (i + 1))ᵀ * (-χ (x s) • gradFac X Y (fac (x s)) (i + 1))) -
       ((-χ (x s) • G) * (hat P (fac (x s)) i)ᵀ + hat P (fac (x s)) i * (-χ (x s) • G)ᵀ)) s := by
    simp only [inv, hat_succ]
    exact (h1.transpose.mul h1).sub (hG.mul hG.transpose)
  have h3 : ((-χ (x s) • gradFac X Y (fac (x s)) (i + 1))ᵀ * fac (x s) (i + 1) +
        (fac (x s) (i + 1))ᵀ * (-χ (x s) • gradFac X Y (fac (x s)) (i + 1))) -
       ((-χ (x s) • G) * (hat P (fac (x s)) i)ᵀ + hat P (fac (x s)) i * (-χ (x s) • G)ᵀ) = 0 := by
    have h4 : hat P (fac (x s)) i * Gᵀ = (gradFac X Y (fac (x s)) (i + 1))ᵀ * fac (x s) (i + 1) := by
      have := congrArg Matrix.transpose hGm
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using this
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    rw [hGm, h4]; abel
  rwa [h3] at h2

/-- The loss does not increase. -/
theorem loss_le (h : IsSlowFlow X Y χ x) {t : ℝ} (ht : 0 ≤ t) : loss X Y (x t) ≤ loss X Y (x 0) := by
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => loss X Y (x s))
      (-(χ (x s) * ‖gradient (loss X Y) (x s)‖ ^ 2)) (Ici 0) s := fun s hs => by
    have h1 : HasGradientAt (loss X Y) (gradient (loss X Y) (x s)) (x s) :=
      (analytic_loss (x s) (mem_univ _)).differentiableAt.hasGradientAt
    have h2 := h1.hasFDerivAt.comp_hasDerivWithinAt s (h.deriv s hs)
    refine h2.congr_deriv ?_
    show ⟪gradient (loss X Y) (x s), -(χ (x s) • gradient (loss X Y) (x s))⟫ = _
    rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hanti : AntitoneOn (fun s => loss X Y (x s)) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Ici] at hs
      exact ((hd s hs.le).hasDerivAt (Ici_mem_nhds hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hs
      rw [((hd s hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv]
      have := mul_nonneg (h.nonneg (x s)) (sq_nonneg ‖gradient (loss X Y) (x s)‖)
      linarith
  exact hanti (mem_Ici.2 le_rfl) ht ht

end IsSlowFlow

/-- **Boundedness.** All slowed down flows that start at `W₀` stay in a fixed ball. -/
theorem exists_uniform_bound (hN : 2 ≤ N) (X : Matrix (Fin (d 0)) (Fin p) ℝ)
    (Y : Matrix (Fin (d N)) (Fin p) ℝ) (W₀ : Point (nPar d N)) :
    ∃ ρ : ℝ, ∀ χ x, IsSlowFlow X Y χ x → x 0 = W₀ → ∀ t, 0 ≤ t → ‖x t‖ ≤ ρ := by
  obtain ⟨Z, hP, hPX⟩ := exists_column_projection X
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  obtain ⟨ρ, hρ⟩ := exists_bound_of_Phi (d := d) hN
    (∑ i ∈ Finset.range (L + 1 - 1), ip (inv (hat (X * Z) (fac W₀)) i) (inv (hat (X * Z) (fac W₀)) i) +
      ((√(2 * loss X Y W₀) + fn Y) * fn Z) ^ 2)
  refine ⟨ρ + ‖vec (L + 1) (one 0 (fac W₀ 0 * (1 - X * Z)))‖, fun χ x h h0 t ht => ?_⟩
  -- the modified chain is bounded
  have h1 : ‖vec (L + 1) (hat (X * Z) (fac (x t)))‖ ≤ ρ := by
    refine hρ _ ?_
    have e1 : ∀ i < L + 1, fac (vec (L + 1) (hat (X * Z) (fac (x t)))) i = hat (X * Z) (fac (x t)) i :=
      fun i hi => fac_vec _ hi
    have e2 : seg (fac (vec (L + 1) (hat (X * Z) (fac (x t))))) 0 (L + 1) =
        pre X (fac (x t)) (L + 1) * Z := by
      rw [seg_congr (fun i _ hi => e1 i hi) (Nat.zero_le _), seg_hat, pre, Matrix.mul_assoc]
    rw [Phi, e2]
    refine add_le_add (Finset.sum_le_sum fun i hi => ?_) ?_
    · have hi' : i + 1 < L + 1 := by have := Finset.mem_range.1 hi; omega
      have e3 : inv (fac (vec (L + 1) (hat (X * Z) (fac (x t))))) i = inv (hat (X * Z) (fac (x t))) i := by
        rw [inv, inv, e1 _ hi', e1 _ (by omega)]
      rw [e3, h.inv_const hPX hP hi' ht, h0]
    · rw [← fn_sq]
      refine pow_le_pow_left₀ (fn_nonneg _) (fn_mul_le_of_le ?_ le_rfl) 2
      have e4 : fn (pre X (fac (x t)) (L + 1) - Y) ≤ √(2 * loss X Y W₀) := by
        refine Real.sqrt_le_sqrt ?_
        have := h.loss_le ht
        rw [h0] at this
        rw [loss] at this
        linarith
      calc fn (pre X (fac (x t)) (L + 1)) = fn ((pre X (fac (x t)) (L + 1) - Y) + Y) := by
            rw [sub_add_cancel]
        _ ≤ _ := (fn_add_le _ _).trans (add_le_add e4 le_rfl)
  -- the passive part is constant
  have h2 : x t = vec (L + 1) (hat (X * Z) (fac (x t))) + vec (L + 1) (one 0 (fac W₀ 0 * (1 - X * Z))) := by
    rw [← vec_add]
    conv_lhs => rw [← vec_fac (x t)]
    refine ext_idx fun i hi a b => ?_
    rw [vec_apply _ hi, vec_apply _ hi, Pi.add_apply]
    rcases i with - | i
    · rw [hat_zero, one_same, ← h0, ← h.passive_const (Nat.succ_pos L) hPX hP ht, ← Matrix.mul_add,
        add_sub_cancel, Matrix.mul_one]
    · rw [hat_succ, one_ne (Nat.succ_ne_zero i), add_zero]
  calc ‖x t‖ ≤ ‖vec (L + 1) (hat (X * Z) (fac (x t)))‖ +
        ‖vec (L + 1) (one 0 (fac W₀ 0 * (1 - X * Z)))‖ := by
        conv_lhs => rw [h2]
        exact norm_add_le _ _
    _ ≤ _ := add_le_add h1 le_rfl

end LinearFlow
