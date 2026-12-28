module

public import LinearFlow.Rates.Tools
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Approximate critical points of `½|T - M|²` on products

`M` is a fixed symmetric matrix and `E = T - M` for a symmetric matrix `T`. If `E T = O(g)` and
`E (T E)^L = O(g^(L+1))`, then `½|E|²` has distance `O(g^(1+1/(2L+1)))` from a finite set of values that
depends only on `M`. All constants are uniform for bounded `T`. This contains the estimates of
Section 10 of the paper, without a chart and without a special treatment of ties.
-/

@[expose] public section


open Matrix

noncomputable section
namespace LinearFlow

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Uniform bounds -/

section bounds
variable {α : Type*} {D : α → Prop}

/-- `|A x| ≤ C h(x)` for all `x` with the property `D`, with one constant `C`. -/
def Bd (D : α → Prop) (A : α → Matrix n n ℝ) (h : α → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, D x → fn (A x) ≤ C * h x

variable {A B : α → Matrix n n ℝ} {h h' : α → ℝ}

theorem Bd.congr (hA : Bd D A h) (e : ∀ x, D x → B x = A x) : Bd D B h := by
  obtain ⟨C, hC, H⟩ := hA
  exact ⟨C, hC, fun x hx => by rw [e x hx]; exact H x hx⟩

theorem Bd.mono (hA : Bd D A h) {c : ℝ} (hc : 0 ≤ c) (e : ∀ x, D x → h x ≤ c * h' x) : Bd D A h' := by
  obtain ⟨C, hC, H⟩ := hA
  refine ⟨C * c, by positivity, fun x hx => (H x hx).trans ?_⟩
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (e x hx) hC

theorem Bd.mul (hA : Bd D A h) (hB : Bd D B h') : Bd D (fun x => A x * B x) fun x => h x * h' x := by
  obtain ⟨C, hC, H⟩ := hA
  obtain ⟨C', hC', H'⟩ := hB
  refine ⟨C * C', by positivity, fun x hx => (fn_mul_le_of_le (H x hx) (H' x hx)).trans (le_of_eq (by ring))⟩

theorem Bd.add (hA : Bd D A h) (hB : Bd D B h) : Bd D (fun x => A x + B x) h := by
  obtain ⟨C, hC, H⟩ := hA
  obtain ⟨C', hC', H'⟩ := hB
  refine ⟨C + C', by positivity, fun x hx => (fn_add_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (H x hx) (H' x hx)

theorem Bd.neg (hA : Bd D A h) : Bd D (fun x => -A x) h := by
  obtain ⟨C, hC, H⟩ := hA
  refine ⟨C, hC, fun x hx => ?_⟩
  have : fn (-A x) = fn (A x) := by rw [← neg_one_smul ℝ (A x), fn_smul]; simp
  rw [this]; exact H x hx

theorem Bd.sub (hA : Bd D A h) (hB : Bd D B h) : Bd D (fun x => A x - B x) h :=
  (hA.add hB.neg).congr fun _ _ => sub_eq_add_neg _ _

theorem Bd.transpose (hA : Bd D A h) : Bd D (fun x => (A x)ᵀ) h := by
  obtain ⟨C, hC, H⟩ := hA
  exact ⟨C, hC, fun x hx => by rw [fn_transpose]; exact H x hx⟩

theorem Bd.const (A : Matrix n n ℝ) : Bd D (fun _ => A) fun _ => 1 :=
  ⟨fn A, fn_nonneg A, fun _ _ => by rw [mul_one]⟩

theorem Bd.mul_one_right (hA : Bd D A h) (hB : Bd D B fun _ => 1) : Bd D (fun x => A x * B x) h :=
  (hA.mul hB).mono zero_le_one fun _ _ => by rw [mul_one, one_mul]

theorem Bd.mul_one_left (hA : Bd D A fun _ => 1) (hB : Bd D B h) : Bd D (fun x => A x * B x) h :=
  (hA.mul hB).mono zero_le_one fun _ _ => by rw [one_mul]

theorem Bd.pow (hA : Bd D A h) (k : ℕ) : Bd D (fun x => A x ^ k) fun x => h x ^ k := by
  induction k with
  | zero => simpa using Bd.const (D := D) (1 : Matrix n n ℝ)
  | succ k ih => simpa only [pow_succ] using ih.mul hA

end bounds

/-! ### Identities -/

section identities
variable {R : Type*} [Ring R] {T P κ M P₀ Z Q : R}

theorem id_QQ (hPP : P * P = P) (hTP : T * P = P * T) :
    T * (T * (1 - P)) = T * (1 - P) * (T * (1 - P)) := by
  linear_combination (norm := noncomm_ring) -(T * T * hPP) + T * hTP * P - T * hTP

theorem id_range (hTQ : T * Q = Q * Q) (hMZ : M * Z = Z * M) (hMZM : M * Z * M = M) :
    M * Z * Q = Z * (M * Z * Q * Q) - Z * (M * Z) * ((T - M) * Q) := by
  linear_combination (norm := noncomm_ring) Z * M * Z * hTQ - Z * hMZM * Q + hMZ * Q

theorem id_kernel (hTQ : T * Q = Q * Q) (hP₀M : P₀ * M = 0) : P₀ * (Q * Q) = P₀ * ((T - M) * Q) := by
  linear_combination (norm := noncomm_ring) -(P₀ * hTQ) + hP₀M * Q

theorem id_PP₀ (hPP : P * P = P) (hTP : T * P = P * T) (hκT : κ * T = P) (hMP₀ : M * P₀ = 0) :
    P * P₀ = κ * (P * (T - M)) * P₀ := by
  linear_combination (norm := noncomm_ring) κ * P * hMP₀ + κ * hTP * P₀ - hκT * P * P₀ - hPP * P₀

theorem id_RP₀ (hPP : P * P = P) (hTP : T * P = P * T) (hMP₀ : M * P₀ = 0) :
    (1 - P) * (T - M) * (1 - P) * P₀ - T * (1 - P) * P₀ =
      -((1 - P) * ((T - M) * P) * (P * P₀)) := by
  linear_combination (norm := noncomm_ring) (1 - P) * (T - M) * hPP * P₀ - (1 - P) * hMP₀ + hTP * P₀

theorem id_QR (hPP : P * P = P) (hTP : T * P = P * T) :
    T * (1 - P) * ((1 - P) * (T - M) * (1 - P)) = (1 - P) * (T * (T - M)) * (1 - P) := by
  linear_combination (norm := noncomm_ring) T * hPP * (T - M) * (1 - P) - hTP * (T - M) * (1 - P)

theorem id_comm (hTP : T * P = P * T) : M * P - P * M = P * (T - M) - (T - M) * P := by
  linear_combination (norm := noncomm_ring) hTP

theorem id_step (A S : R) (j : ℕ) : A ^ (j + 1) * P₀ - S ^ (j + 1) * P₀ =
    A * (A ^ j * P₀ - S ^ j * P₀) + (A * P₀ - S * P₀) * (S ^ j * P₀) +
      (A - S) * ((1 - P₀) * S ^ j) * P₀ := by
  rw [pow_succ', pow_succ']; noncomm_ring

theorem id_chain {A X V R' : R} (hPP : P * P = P) (hA : A = (1 - P) * V * (1 - P)) (k : ℕ) :
    R' * A ^ (k + 1) - (1 - P) * (X * V) * (1 - P) =
      (R' * A ^ k - (1 - P) * X * (1 - P)) * A - (1 - P) * (X * P) * (P * V) * (1 - P) := by
  have h : R' * A ^ (k + 1) = R' * A ^ k * A := by rw [pow_succ, mul_assoc]
  rw [h, sub_mul, hA]
  linear_combination (norm := noncomm_ring) 2 * ((1 - P) * X * hPP * V * (1 - P))

end identities

/-- The decomposition of `½|T - M|²`. -/
theorem half_norm_identity {T M P : Matrix n n ℝ} (hT : Tᵀ = T) (hM : Mᵀ = M) (hPt : Pᵀ = P)
    (hPP : P * P = P) (hTP : T * P = P * T) :
    1 / 2 * ip (T - M) (T - M) = 1 / 2 * ip M M - 1 / 2 * (M * M * P).trace +
      1 / 2 * ip ((T - M) * P) ((T - M) * P) +
      (T * (1 - P) * ((1 - P) * (T - M) * (1 - P))).trace - 1 / 2 * (T * (1 - P) * (T * (1 - P))).trace := by
  have e1 : ip (T - M) (T - M) = (T * T).trace - 2 * (T * M).trace + (M * M).trace := by
    rw [ip_eq_trace, Matrix.transpose_sub, hT, hM, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm M T]
    ring
  have e2 : ip M M = (M * M).trace := by rw [ip_eq_trace, hM]
  have e3 : (M * T * P).trace = (T * M * P).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm M, hTP, Matrix.mul_assoc, Matrix.trace_mul_comm P,
      Matrix.mul_assoc]
  have e4 : ip ((T - M) * P) ((T - M) * P) =
      (T * T * P).trace - 2 * (T * M * P).trace + (M * M * P).trace := by
    rw [ip_eq_trace, Matrix.transpose_mul, Matrix.transpose_sub, hT, hM, hPt, Matrix.mul_assoc,
      Matrix.trace_mul_comm P, Matrix.mul_assoc, Matrix.mul_assoc, hPP, ← Matrix.mul_assoc]
    rw [show (T - M) * (T - M) * P = T * T * P - T * M * P - M * T * P + M * M * P by noncomm_ring,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, e3]
    ring
  have hCC : (1 - P) * (1 - P) = 1 - P := by
    linear_combination (norm := noncomm_ring) hPP
  have e5 : (T * (1 - P) * ((1 - P) * (T - M) * (1 - P))).trace =
      (T * T).trace - (T * M).trace - (T * T * P).trace + (T * M * P).trace := by
    rw [id_QR hPP hTP, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hCC]
    rw [show T * (T - M) * (1 - P) = T * T - T * M - T * T * P + T * M * P by noncomm_ring,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
  have e6 : (T * (1 - P) * (T * (1 - P))).trace = (T * T).trace - (T * T * P).trace := by
    rw [← id_QQ hPP hTP, show T * (T * (1 - P)) = T * T - T * T * P by noncomm_ring, Matrix.trace_sub]
  rw [e1, e2, e4, e5, e6]; ring

/-- A symmetric matrix `Z` with `M Z M = M` that commutes with `M`. -/
theorem exists_symm_pinv {M : Matrix n n ℝ} (hM : Mᵀ = M) :
    ∃ Z : Matrix n n ℝ, Zᵀ = Z ∧ M * Z = Z * M ∧ M * Z * M = M := by
  obtain ⟨U, m, hU, -, hMU⟩ := exists_diagonalization hM
  have hmul : ∀ b c : n → ℝ, U * diagonal b * Uᵀ * (U * diagonal c * Uᵀ) =
      U * diagonal (fun i => b i * c i) * Uᵀ := fun b c => by
    calc U * diagonal b * Uᵀ * (U * diagonal c * Uᵀ) = U * diagonal b * (Uᵀ * U) * diagonal c * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
  refine ⟨U * diagonal (fun i => (m i)⁻¹) * Uᵀ, ?_, ?_, ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · rw [hMU, hmul, hmul]; congr 3; funext i; ring
  · rw [hMU, hmul, hmul]; congr 3; funext i
    by_cases h : m i = 0
    · simp [h]
    · field_simp

/-! ### The estimate -/

/-- A symmetric matrix `T`, a number `g` and a spectral cut `P`, `κ` of `T`. -/
structure Cfg (n : Type*) where
  T : Matrix n n ℝ
  g : ℝ
  P : Matrix n n ℝ
  κ : Matrix n n ℝ

/-- The assumptions on `T`, `g` and the cut. -/
structure Good (M : Matrix n n ℝ) (L : ℕ) (K K' δ : ℝ) (x : Cfg n) : Prop where
  symm : x.Tᵀ = x.T
  bound : fn x.T ≤ K
  g_nonneg : 0 ≤ x.g
  g_le : x.g ≤ 1
  first : fn ((x.T - M) * x.T) ≤ x.g
  chain : fn ((x.T - M) * (x.T * (x.T - M)) ^ L) ≤ x.g ^ (L + 1)
  P_symm : x.Pᵀ = x.P
  PP : x.P * x.P = x.P
  TP : x.T * x.P = x.P * x.T
  κT : x.κ * x.T = x.P
  Tκ : x.T * x.κ = x.P
  κ_bound : fn x.κ ≤ K'
  small : fn (x.T * (1 - x.P)) ≤ δ

variable {M Z : Matrix n n ℝ} {L : ℕ} {K K' δ : ℝ}

section estimate
variable (hM : Mᵀ = M) (hZ : Zᵀ = Z) (hMZ : M * Z = Z * M) (hMZM : M * Z * M = M) (hδ : fn Z * δ ≤ 1 / 2)

theorem bd_E : Bd (Good M L K K' δ) (fun x => x.T - M) fun _ => 1 := by
  have h1 : Bd (Good M L K K' δ) (fun x : Cfg n => x.T) fun _ => 1 :=
    ⟨|K|, abs_nonneg K, fun x hx => by rw [mul_one]; exact hx.bound.trans (le_abs_self K)⟩
  exact h1.sub (Bd.const M)

theorem bd_κ : Bd (Good M L K K' δ) (fun x : Cfg n => x.κ) fun _ => 1 :=
  ⟨|K'|, abs_nonneg K', fun x hx => by rw [mul_one]; exact hx.κ_bound.trans (le_abs_self K')⟩

theorem bd_T : Bd (Good M L K K' δ) (fun x : Cfg n => x.T) fun _ => 1 :=
  ⟨|K|, abs_nonneg K, fun x hx => by rw [mul_one]; exact hx.bound.trans (le_abs_self K)⟩

theorem bd_P : Bd (Good M L K K' δ) (fun x : Cfg n => x.P) fun _ => 1 :=
  (bd_κ.mul_one_left bd_T).congr fun _ hx => hx.κT.symm

theorem bd_C : Bd (Good M L K K' δ) (fun x : Cfg n => 1 - x.P) fun _ => 1 := (Bd.const 1).sub bd_P

theorem bd_ET : Bd (Good M L K K' δ) (fun x => (x.T - M) * x.T) fun x => x.g :=
  ⟨1, zero_le_one, fun x hx => by rw [one_mul]; exact hx.first⟩

include hM in
theorem bd_TE : Bd (Good M L K K' δ) (fun x => x.T * (x.T - M)) fun x => x.g :=
  bd_ET.transpose.congr fun x hx => by rw [Matrix.transpose_mul, Matrix.transpose_sub, hx.symm, hM]

theorem bd_EP : Bd (Good M L K K' δ) (fun x => (x.T - M) * x.P) fun x => x.g :=
  (bd_ET.mul_one_right bd_κ).congr fun x hx => by rw [Matrix.mul_assoc, hx.Tκ]

include hM in
theorem bd_PE : Bd (Good M L K K' δ) (fun x => x.P * (x.T - M)) fun x => x.g :=
  bd_EP.transpose.congr fun x hx => by
    rw [Matrix.transpose_mul, Matrix.transpose_sub, hx.symm, hx.P_symm, hM]

theorem bd_Q : Bd (Good M L K K' δ) (fun x : Cfg n => x.T * (1 - x.P)) fun x => fn (x.T * (1 - x.P)) :=
  ⟨1, zero_le_one, fun x _ => by rw [one_mul]⟩

theorem bd_Q1 : Bd (Good M L K K' δ) (fun x : Cfg n => x.T * (1 - x.P)) fun _ => 1 := bd_T.mul_one_left bd_C

theorem Q_symm {x : Cfg n} (hx : Good M L K K' δ x) : (x.T * (1 - x.P))ᵀ = x.T * (1 - x.P) := by
  rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hx.symm, hx.P_symm,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hx.TP]

theorem bd_EQ : Bd (Good M L K K' δ) (fun x => (x.T - M) * (x.T * (1 - x.P))) fun x => x.g :=
  (bd_ET.mul_one_right bd_C).congr fun x _ => by rw [Matrix.mul_assoc]

include hMZ hMZM hδ in
/-- The part of `Q` in the range of `M` is `O(g)`. -/
theorem bd_rangeQ : Bd (Good M L K K' δ) (fun x : Cfg n => M * Z * (x.T * (1 - x.P))) fun x => x.g := by
  obtain ⟨C, hC, H⟩ := (((Bd.const Z).mul_one_left (Bd.const (M * Z))).mul_one_left bd_EQ :
    Bd (Good M L K K' δ) (fun x => Z * (M * Z) * ((x.T - M) * (x.T * (1 - x.P)))) fun x => x.g)
  refine ⟨2 * C, by positivity, fun x hx => ?_⟩
  have h1 := H x hx
  have h2 := id_range (id_QQ hx.PP hx.TP) hMZ hMZM
  have h3 : fn (M * Z * (x.T * (1 - x.P))) ≤
      fn Z * (fn (M * Z * (x.T * (1 - x.P))) * fn (x.T * (1 - x.P))) + C * x.g := by
    conv_lhs => rw [h2, sub_eq_add_neg]
    refine (fn_add_le _ _).trans (add_le_add ?_ ?_)
    · exact fn_mul_le_of_le le_rfl (fn_mul_le _ _)
    · rw [← neg_one_smul ℝ, fn_smul, abs_neg, abs_one, one_mul]; exact h1
  have h4 : fn Z * (fn (M * Z * (x.T * (1 - x.P))) * fn (x.T * (1 - x.P))) ≤
      1 / 2 * fn (M * Z * (x.T * (1 - x.P))) := by
    calc fn Z * (fn (M * Z * (x.T * (1 - x.P))) * fn (x.T * (1 - x.P)))
        ≤ fn Z * (fn (M * Z * (x.T * (1 - x.P))) * δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.small (fn_nonneg _)) (fn_nonneg _)
      _ = fn Z * δ * fn (M * Z * (x.T * (1 - x.P))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hδ (fn_nonneg _)
  linarith

include hMZ hMZM hδ in
/-- `Q² = O(g)`. -/
theorem bd_QQ : Bd (Good M L K K' δ) (fun x : Cfg n => x.T * (1 - x.P) * (x.T * (1 - x.P))) fun x => x.g := by
  have h1 := ((bd_rangeQ (L := L) (K := K) (K' := K') hMZ hMZM hδ).mul_one_right bd_Q1).add
    ((Bd.const (1 - M * Z)).mul_one_left bd_EQ)
  refine h1.congr fun x hx => ?_
  have hP₀M : (1 - M * Z) * M = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hMZM, sub_self]
  rw [← id_kernel (id_QQ hx.PP hx.TP) hP₀M]
  noncomm_ring

include hMZ hMZM hδ in
theorem sq_le_g : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Cfg n, Good M L K K' δ x →
    fn (x.T * (1 - x.P)) ^ 2 ≤ C * x.g := by
  obtain ⟨C, hC, H⟩ := bd_QQ (L := L) (K := K) (K' := K') hMZ hMZM hδ
  refine ⟨Fintype.card n * C, mul_nonneg (Nat.cast_nonneg _) hC, fun x hx => ?_⟩
  have h1 : fn (x.T * (1 - x.P)) ^ 2 = (x.T * (1 - x.P) * (x.T * (1 - x.P))).trace := by
    rw [fn_sq, ip_eq_trace, Q_symm hx]
  rw [h1]
  calc (x.T * (1 - x.P) * (x.T * (1 - x.P))).trace
      ≤ |(x.T * (1 - x.P) * (x.T * (1 - x.P))).trace| := le_abs_self _
    _ ≤ Fintype.card n * fn (x.T * (1 - x.P) * (x.T * (1 - x.P))) := abs_trace_le _
    _ ≤ Fintype.card n * (C * x.g) := mul_le_mul_of_nonneg_left (H x hx) (Nat.cast_nonneg _)
    _ = _ := by ring

include hMZ hMZM hM in
/-- `P P₀ = O(g)` for the projection `P₀` onto the kernel of `M`. -/
theorem bd_PP₀ : Bd (Good M L K K' δ) (fun x : Cfg n => x.P * (1 - M * Z)) fun x => x.g := by
  have hMP₀ : M * (1 - M * Z) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hMZ, ← Matrix.mul_assoc, hMZM, sub_self]
  exact ((bd_κ.mul_one_left (bd_PE hM)).mul_one_right (Bd.const (1 - M * Z))).congr fun x hx =>
    id_PP₀ hx.PP hx.TP hx.κT hMP₀

include hMZ hMZM hM in
theorem bd_RP₀ : Bd (Good M L K K' δ) (fun x : Cfg n => (1 - x.P) * (x.T - M) * (1 - x.P) * (1 - M * Z) -
    x.T * (1 - x.P) * (1 - M * Z)) fun x => x.g * x.g := by
  have hMP₀ : M * (1 - M * Z) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hMZ, ← Matrix.mul_assoc, hMZM, sub_self]
  exact ((bd_C.mul_one_left bd_EP).mul (bd_PP₀ hM hMZ hMZM)).neg.congr fun x hx =>
    id_RP₀ hx.PP hx.TP hMP₀

include hM in
theorem bd_A : Bd (Good M L K K' δ) (fun x : Cfg n => x.T * (1 - x.P) * ((1 - x.P) * (x.T - M) * (1 - x.P)))
    fun x => x.g :=
  ((bd_C.mul_one_left (bd_TE hM)).mul_one_right bd_C).congr fun _ hx => id_QR hx.PP hx.TP

include hM hMZ hMZM hδ in
/-- The powers of `Q R` on the kernel of `M`. -/
theorem bd_pow (i : ℕ) : Bd (Good M L K K' δ) (fun x : Cfg n =>
    (x.T * (1 - x.P) * ((1 - x.P) * (x.T - M) * (1 - x.P))) ^ (i + 1) * (1 - M * Z) -
      (x.T * (1 - x.P) * (x.T * (1 - x.P))) ^ (i + 1) * (1 - M * Z))
    fun x => fn (x.T * (1 - x.P)) * x.g ^ (i + 1) := by
  -- the case of the first power
  have hbase : Bd (Good M L K K' δ) (fun x : Cfg n => x.T * (1 - x.P) * ((1 - x.P) * (x.T - M) * (1 - x.P)) * (1 - M * Z) -
      x.T * (1 - x.P) * (x.T * (1 - x.P)) * (1 - M * Z)) fun x => fn (x.T * (1 - x.P)) * (x.g * x.g) :=
    (bd_Q.mul (bd_RP₀ hM hMZ hMZM)).congr fun x _ => by noncomm_ring
  have hg : ∀ x : Cfg n, Good M L K K' δ x → x.g * x.g ≤ x.g := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx.g_le hx.g_nonneg
    rwa [mul_one] at this
  induction i with
  | zero =>
    refine (hbase.mono zero_le_one fun x hx => ?_).congr fun x _ => by simp only [zero_add, pow_one]
    rw [one_mul, zero_add, pow_one]
    exact mul_le_mul_of_nonneg_left (hg x hx) (fn_nonneg _)
  | succ i ih =>
    have hS := bd_QQ (L := L) (K := K) (K' := K') hMZ hMZM hδ
    have hA := bd_A (L := L) (K := K) (K' := K') (δ := δ) hM
    -- the part of `Q^(2j)` in the range of `M`
    have hr : Bd (Good M L K K' δ) (fun x : Cfg n => (1 - (1 - M * Z)) * (x.T * (1 - x.P) * (x.T * (1 - x.P))) ^ (i + 1))
        fun x => x.g * (fn (x.T * (1 - x.P)) * x.g ^ i) :=
      ((bd_rangeQ hMZ hMZM hδ).mul (bd_Q.mul (hS.pow i))).congr fun x _ => by
        rw [pow_succ']; noncomm_ring
    have t1 := hA.mul ih
    have t2 := hbase.mul_one_right (Bd.const (1 - M * Z)) |>.mul (hS.pow (i + 1))
    have t2' : Bd (Good M L K K' δ) (fun x : Cfg n =>
        (x.T * (1 - x.P) * ((1 - x.P) * (x.T - M) * (1 - x.P)) * (1 - M * Z) -
          x.T * (1 - x.P) * (x.T * (1 - x.P)) * (1 - M * Z)) *
        ((x.T * (1 - x.P) * (x.T * (1 - x.P))) ^ (i + 1) * (1 - M * Z)))
        fun x => fn (x.T * (1 - x.P)) * (x.g * x.g) * x.g ^ (i + 1) :=
      hbase.mul ((hS.pow (i + 1)).mul_one_right (Bd.const (1 - M * Z)))
    have t3 := ((hA.sub hS).mul hr).mul_one_right (Bd.const (1 - M * Z))
    have hb : ∀ x : Cfg n, Good M L K K' δ x → 0 ≤ fn (x.T * (1 - x.P)) * x.g ^ (i + 1 + 1) := fun x hx =>
      mul_nonneg (fn_nonneg _) (pow_nonneg hx.g_nonneg _)
    have t1' := t1.mono (h' := fun x => fn (x.T * (1 - x.P)) * x.g ^ (i + 1 + 1)) zero_le_one fun x _ =>
      le_of_eq (by ring)
    have t2'' := t2'.mono (h' := fun x => fn (x.T * (1 - x.P)) * x.g ^ (i + 1 + 1)) zero_le_one fun x hx => by
      calc fn (x.T * (1 - x.P)) * (x.g * x.g) * x.g ^ (i + 1)
          ≤ fn (x.T * (1 - x.P)) * x.g * x.g ^ (i + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg x hx) (fn_nonneg _))
              (pow_nonneg hx.g_nonneg _)
        _ = _ := by ring
    have t3' := t3.mono (h' := fun x => fn (x.T * (1 - x.P)) * x.g ^ (i + 1 + 1)) zero_le_one fun x _ =>
      le_of_eq (by ring)
    exact ((t1'.add t2'').add t3').congr fun x _ => id_step _ _ (i + 1)

include hM in
/-- The chain estimate for the residual part. -/
theorem bd_chain (k : ℕ) : Bd (Good M L K K' δ) (fun x : Cfg n =>
    (1 - x.P) * (x.T - M) * (1 - x.P) *
        (x.T * (1 - x.P) * ((1 - x.P) * (x.T - M) * (1 - x.P))) ^ k -
      (1 - x.P) * ((x.T - M) * (x.T * (x.T - M)) ^ k) * (1 - x.P)) fun x => x.g ^ (k + 1) := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, fun _ _ => ?_⟩
    simp only [pow_zero, Matrix.mul_one, sub_self, fn_zero, zero_mul, le_refl]
  | succ k ih =>
    have hXP : Bd (Good M L K K' δ) (fun x : Cfg n => (x.T - M) * (x.T * (x.T - M)) ^ k * x.P) fun x => x.g ^ k * x.g :=
      ((bd_ET.pow k).mul bd_EP).congr fun x _ => by
        rw [← mul_pow_mul, Matrix.mul_assoc]
    have hPV : Bd (Good M L K K' δ) (fun x : Cfg n => x.P * (x.T * (x.T - M))) fun x => x.g :=
      bd_P.mul_one_left (bd_TE hM)
    have t1 := ih.mul (bd_A hM)
    have t2 := ((bd_C.mul_one_left hXP).mul hPV).mul_one_right bd_C
    have t1' := t1.mono (h' := fun x => x.g ^ (k + 1 + 1)) zero_le_one fun x _ => le_of_eq (by ring)
    have t2' := t2.mono (h' := fun x => x.g ^ (k + 1 + 1)) zero_le_one fun x _ => le_of_eq (by ring)
    refine (t1'.sub t2').congr fun x hx => ?_
    have e : (x.T - M) * (x.T * (x.T - M)) ^ (k + 1) =
        (x.T - M) * (x.T * (x.T - M)) ^ k * (x.T * (x.T - M)) := by rw [pow_succ, Matrix.mul_assoc]
    rw [e]
    exact id_chain hx.PP (id_QR hx.PP hx.TP) k

include hM in
theorem bd_RA : Bd (Good M L K K' δ) (fun x : Cfg n => (1 - x.P) * (x.T - M) * (1 - x.P) *
    (x.T * (1 - x.P) * ((1 - x.P) * (x.T - M) * (1 - x.P))) ^ L) fun x => x.g ^ (L + 1) := by
  have h1 : Bd (Good M L K K' δ) (fun x : Cfg n => (x.T - M) * (x.T * (x.T - M)) ^ L) fun x => x.g ^ (L + 1) :=
    ⟨1, zero_le_one, fun x hx => by rw [one_mul]; exact hx.chain⟩
  exact ((bd_chain hM L).add ((bd_C.mul_one_left h1).mul_one_right bd_C)).congr fun x _ => by abel

include hM hZ hMZ hMZM hδ in
/-- The main estimate for the residual part: `Q^(2L+1) = O(g^(L+1))`. -/
theorem bd_Q_pow (hL : 1 ≤ L) : Bd (Good M L K K' δ) (fun x : Cfg n =>
    x.T * (1 - x.P) * (x.T * (1 - x.P) * (x.T * (1 - x.P))) ^ L) fun x => x.g ^ (L + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, L = i + 1 := ⟨L - 1, by omega⟩
  obtain ⟨c, hc, hb2⟩ := sq_le_g (L := i + 1) (K := K) (K' := K') hMZ hMZM hδ
  have hP₀t : (1 - M * Z)ᵀ = 1 - M * Z := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hM, hZ, hMZ]
  have hS := bd_QQ (L := i + 1) (K := K) (K' := K') hMZ hMZM hδ
  have hrQ := bd_rangeQ (L := i + 1) (K := K) (K' := K') hMZ hMZM hδ
  -- the transposed version of `bd_RP₀`
  have hP₀R : Bd (Good M (i + 1) K K' δ) (fun x : Cfg n =>
      (1 - M * Z) * ((1 - x.P) * (x.T - M) * (1 - x.P)) - (1 - M * Z) * (x.T * (1 - x.P)))
      fun x => x.g * x.g :=
    (bd_RP₀ hM hMZ hMZM).transpose.congr fun x hx => by
      have h1 : ((1 - x.P) * (x.T - M) * (1 - x.P))ᵀ = (1 - x.P) * (x.T - M) * (1 - x.P) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hx.symm, hx.P_symm,
          hM, Matrix.mul_assoc]
      rw [Matrix.transpose_sub, Matrix.transpose_mul _ (1 - M * Z), Matrix.transpose_mul _ (1 - M * Z),
        h1, Q_symm hx, hP₀t]
  have hmain := ((Bd.const (1 - M * Z)).mul_one_left (bd_RA hM)).mul_one_right (Bd.const (1 - M * Z))
    (D := (Good M (i + 1) K K' δ))
  have hpow := bd_pow (L := i + 1) (K := K) (K' := K') hM hMZ hMZM hδ i
  have gpow : ∀ x : Cfg n, Good M (i + 1) K K' δ x → ∀ k, 0 ≤ x.g ^ k := fun x hx k =>
    pow_nonneg hx.g_nonneg k
  have hbd1 : ∀ x : Cfg n, Good M (i + 1) K K' δ x → fn (x.T * (1 - x.P)) * x.g ≤ c * 1 + 1 := fun x hx => by
    have h1 := hb2 x hx
    have h2 := hx.g_le
    have h3 := hx.g_nonneg
    have h4 : fn (x.T * (1 - x.P)) * x.g ≤ fn (x.T * (1 - x.P)) * 1 :=
      mul_le_mul_of_nonneg_left h2 (fn_nonneg _)
    nlinarith [sq_nonneg (fn (x.T * (1 - x.P)) - 1), mul_le_mul_of_nonneg_left h2 hc]
  -- `P₀ Q^(2L+1) P₀`
  have u1 : Bd (Good M (i + 1) K K' δ) (fun x : Cfg n =>
      ((1 - M * Z) * ((1 - x.P) * (x.T - M) * (1 - x.P)) - (1 - M * Z) * (x.T * (1 - x.P))) *
        ((x.T * (1 - x.P) * ((1 - x.P) * (x.T - M) * (1 - x.P))) ^ (i + 1) * (1 - M * Z) -
          (x.T * (1 - x.P) * (x.T * (1 - x.P))) ^ (i + 1) * (1 - M * Z))) fun x => x.g ^ (i + 1 + 1) :=
    (hP₀R.mul hpow).mono (c := c * 1 + 1) (by positivity) fun x hx => by
      calc x.g * x.g * (fn (x.T * (1 - x.P)) * x.g ^ (i + 1))
          = fn (x.T * (1 - x.P)) * x.g * x.g ^ (i + 1 + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hbd1 x hx) (gpow x hx _)
  have u2 : Bd (Good M (i + 1) K K' δ) (fun x : Cfg n =>
      (1 - M * Z) * (x.T * (1 - x.P)) *
        ((x.T * (1 - x.P) * ((1 - x.P) * (x.T - M) * (1 - x.P))) ^ (i + 1) * (1 - M * Z) -
          (x.T * (1 - x.P) * (x.T * (1 - x.P))) ^ (i + 1) * (1 - M * Z))) fun x => x.g ^ (i + 1 + 1) :=
    (((Bd.const (1 - M * Z)).mul_one_left bd_Q).mul hpow).mono hc fun x hx => by
      calc fn (x.T * (1 - x.P)) * (fn (x.T * (1 - x.P)) * x.g ^ (i + 1))
          = fn (x.T * (1 - x.P)) ^ 2 * x.g ^ (i + 1) := by ring
        _ ≤ c * x.g * x.g ^ (i + 1) := mul_le_mul_of_nonneg_right (hb2 x hx) (gpow x hx _)
        _ = _ := by ring
  have u3 : Bd (Good M (i + 1) K K' δ) (fun x : Cfg n =>
      ((1 - M * Z) * ((1 - x.P) * (x.T - M) * (1 - x.P)) - (1 - M * Z) * (x.T * (1 - x.P))) *
        ((x.T * (1 - x.P) * (x.T * (1 - x.P))) ^ (i + 1) * (1 - M * Z))) fun x => x.g ^ (i + 1 + 1) :=
    (hP₀R.mul ((hS.pow (i + 1)).mul_one_right (Bd.const (1 - M * Z)))).mono zero_le_one fun x hx => by
      calc x.g * x.g * x.g ^ (i + 1) ≤ x.g * 1 * x.g ^ (i + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.g_le hx.g_nonneg) (gpow x hx _)
        _ = _ := by ring
  -- the parts in the range of `M`
  have u4 := (hrQ.mul (hS.pow (i + 1))).mono (h' := fun x => x.g ^ (i + 1 + 1)) zero_le_one fun x _ =>
    le_of_eq (by ring)
  have hQr : Bd (Good M (i + 1) K K' δ) (fun x : Cfg n => x.T * (1 - x.P) * (M * Z))
      fun x => x.g := hrQ.transpose.congr fun x hx => by
    rw [Matrix.transpose_mul (M * Z), Q_symm hx, Matrix.transpose_mul M, hM, hZ, hMZ]
  have u5 := ((Bd.const (1 - M * Z)).mul_one_left ((hS.pow (i + 1)).mul hQr)).mono
    (h' := fun x => x.g ^ (i + 1 + 1)) zero_le_one fun x _ => le_of_eq (by ring)
  refine ((((hmain.sub u1).sub u2).sub u3).add (u4.add u5)).congr fun x _ => ?_
  have hcomm : (x.T * (1 - x.P) * (x.T * (1 - x.P))) ^ (i + 1) * (x.T * (1 - x.P)) =
      x.T * (1 - x.P) * (x.T * (1 - x.P) * (x.T * (1 - x.P))) ^ (i + 1) := mul_pow_mul _ _ _
  obtain ⟨S', hS'⟩ : ∃ S', S' = (x.T * (1 - x.P) * (x.T * (1 - x.P))) ^ (i + 1) := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = (x.T * (1 - x.P) * ((1 - x.P) * (x.T - M) * (1 - x.P))) ^ (i + 1) :=
    ⟨_, rfl⟩
  rw [← hS'] at hcomm ⊢
  rw [← hA']
  have e : S' * (x.T * (1 - x.P) * (M * Z)) = x.T * (1 - x.P) * S' * (M * Z) := by
    rw [← Matrix.mul_assoc, hcomm]
  rw [e]
  noncomm_ring

end estimate

end LinearFlow
