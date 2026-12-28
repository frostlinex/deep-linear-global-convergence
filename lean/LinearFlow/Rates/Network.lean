module

public import LinearFlow.Rates.Values
public import LinearFlow.Network.Bounded
public import Mathlib.Data.Matrix.Block

/-!
# The gradient inequality for the network (Section 10)

At every critical point of the loss the Łojasiewicz gradient inequality holds with the exponent
`1 - 1/(2N)`, where `N ≥ 2` is the depth. The estimate for symmetric matrices is applied to the
symmetric block matrix with the off-diagonal blocks `T = W_N ⋯ W_1 X` and `Tᵀ`.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

/-! ### Block matrices -/

section blocks
variable {q p : ℕ}

/-- The symmetric block matrix with off-diagonal blocks `A` and `Aᵀ`. -/
def dil (A : Matrix (Fin q) (Fin p) ℝ) : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ :=
  fromBlocks 0 A Aᵀ 0

theorem dil_transpose (A : Matrix (Fin q) (Fin p) ℝ) : (dil A)ᵀ = dil A := by
  rw [dil, fromBlocks_transpose, transpose_transpose, transpose_zero, transpose_zero]

theorem dil_sub (A B : Matrix (Fin q) (Fin p) ℝ) : dil A - dil B = dil (A - B) := by
  ext (i | i) (j | j) <;> simp [dil]

theorem ip_fromBlocks {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (A A' : Matrix m n ℝ) (B B' : Matrix m n' ℝ) (C C' : Matrix m' n ℝ) (D D' : Matrix m' n' ℝ) :
    ip (fromBlocks A B C D) (fromBlocks A' B' C' D') = ip A A' + ip B B' + ip C C' + ip D D' := by
  simp only [ip, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Finset.sum_add_distrib]
  ring

theorem ip_dil (A B : Matrix (Fin q) (Fin p) ℝ) : ip (dil A) (dil B) = 2 * ip A B := by
  rw [dil, dil, ip_fromBlocks, ip_transpose]; simp; ring

theorem fn_fromBlocks_le {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (A : Matrix m n ℝ) (B : Matrix m n' ℝ) (C : Matrix m' n ℝ) (D : Matrix m' n' ℝ) :
    fn (fromBlocks A B C D) ≤ fn A + fn B + fn C + fn D := by
  have hA := fn_nonneg A; have hB := fn_nonneg B; have hC := fn_nonneg C; have hD := fn_nonneg D
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [ip_fromBlocks, ← fn_sq, ← fn_sq, ← fn_sq, ← fn_sq]
  nlinarith [mul_nonneg hA hB, mul_nonneg hA hC, mul_nonneg hA hD, mul_nonneg hB hC, mul_nonneg hB hD,
    mul_nonneg hC hD]

theorem fn_dil_le (A : Matrix (Fin q) (Fin p) ℝ) : fn (dil A) ≤ 2 * fn A := by
  refine (fn_fromBlocks_le _ _ _ _).trans (le_of_eq ?_)
  rw [fn_zero, fn_zero, fn_transpose]; ring

theorem dil_mul_dil (A B : Matrix (Fin q) (Fin p) ℝ) :
    dil A * dil B = fromBlocks (A * Bᵀ) 0 0 (Aᵀ * B) := by
  rw [dil, dil, fromBlocks_multiply]; simp

/-- `𝔼 𝕋` in terms of the blocks. -/
theorem fn_dil_first (E T : Matrix (Fin q) (Fin p) ℝ) :
    fn (dil E * dil T) ≤ fn (E * Tᵀ) + fn (Tᵀ * E) := by
  rw [dil_mul_dil]
  refine (fn_fromBlocks_le _ _ _ _).trans (le_of_eq ?_)
  have : fn (Eᵀ * T) = fn (Tᵀ * E) := by rw [← fn_transpose, transpose_mul, transpose_transpose]
  rw [fn_zero, fn_zero, this]; ring

/-- `𝔼 (𝕋 𝔼)^L` in terms of the blocks. -/
theorem fn_dil_chain (E T : Matrix (Fin q) (Fin p) ℝ) (L : ℕ) :
    fn (dil E * (dil T * dil E) ^ L) ≤ 2 * fn (E * (Tᵀ * E) ^ L) := by
  have h1 : dil E * (dil T * dil E) ^ L =
      fromBlocks 0 (E * (Tᵀ * E) ^ L) (Eᵀ * (T * Eᵀ) ^ L) 0 := by
    rw [dil_mul_dil, fromBlocks_diagonal_pow, dil, fromBlocks_multiply]; simp
  have h2 : Eᵀ * (T * Eᵀ) ^ L = (E * (Tᵀ * E) ^ L)ᵀ := by
    have h3 : ∀ k : ℕ, Eᵀ * (T * Eᵀ) ^ k = (Eᵀ * T) ^ k * Eᵀ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ]; simp only [Matrix.mul_assoc]
    rw [h3, transpose_mul, transpose_pow, transpose_mul, transpose_transpose]
  rw [h1]
  refine (fn_fromBlocks_le _ _ _ _).trans (le_of_eq ?_)
  rw [fn_zero, fn_zero, h2, fn_transpose]; ring

end blocks

variable {d : ℕ → ℕ} {p : ℕ}

/-! ### The equations of an approximate critical point -/

section chain
variable {N : ℕ} {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d N)) (Fin p) ℝ} {A : Chain d}

/-- The product of the partial gradients. -/
theorem seg_gradFac {k : ℕ} (hk : k + 1 ≤ N) : seg (gradFac X Y A) 0 (k + 1) =
    (suf N A (k + 1))ᵀ * ((pre X A N - Y) * ((pre X A N)ᵀ * (pre X A N - Y)) ^ k) * Xᵀ := by
  induction k with
  | zero =>
    rw [seg_succ _ le_rfl, seg_self, Matrix.mul_one, gradFac, pre_zero, pow_zero, Matrix.mul_one]
  | succ k ih =>
    rw [seg_succ _ (Nat.zero_le _), ih (by omega), gradFac]
    have h1 : (pre X A (k + 1))ᵀ * (suf N A (k + 1))ᵀ = (pre X A N)ᵀ := by
      rw [← transpose_mul, suf_mul_pre (by omega)]
    calc (suf N A (k + 1 + 1))ᵀ * (pre X A N - Y) * (pre X A (k + 1))ᵀ *
          ((suf N A (k + 1))ᵀ * ((pre X A N - Y) * ((pre X A N)ᵀ * (pre X A N - Y)) ^ k) * Xᵀ)
        = (suf N A (k + 1 + 1))ᵀ * ((pre X A N - Y) * (((pre X A (k + 1))ᵀ * (suf N A (k + 1))ᵀ) *
            (pre X A N - Y) * ((pre X A N)ᵀ * (pre X A N - Y)) ^ k)) * Xᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, pow_succ']

theorem fn_seg_le {B : Chain d} {g : ℝ} (_hg : 0 ≤ g) (h : ∀ i < N, fn (B i) ≤ g) {k : ℕ} (hk : k + 1 ≤ N) :
    fn (seg B 0 (k + 1)) ≤ g ^ (k + 1) := by
  induction k with
  | zero => rw [seg_succ _ le_rfl, seg_self, Matrix.mul_one]; simpa using h 0 (by omega)
  | succ k ih =>
    rw [seg_succ _ (Nat.zero_le _), pow_succ, mul_comm]
    exact fn_mul_le_of_le (h _ (by omega)) (ih (by omega))

theorem fn_gradFac_le (W : Point (nPar d N)) {i : ℕ} (hi : i < N) :
    fn (gradFac X Y (fac W) i) ≤ ‖gradient (loss X Y) W‖ := by
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
  rw [gradient_loss, ← real_inner_self_eq_norm_sq, inner_vec]
  exact Finset.single_le_sum (f := fun i : Fin N => ip (gradFac X Y (fac W) i) (gradFac X Y (fac W) i))
    (fun i _ => ip_self_nonneg _) (Finset.mem_univ (⟨i, hi⟩ : Fin N))

end chain

section network
variable {L : ℕ} {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ}
  {Z : Matrix (Fin (d 0)) (Fin p) ℝ}

/-- Multiplication by the projection onto the row space of `X` does not change `T`. -/
theorem pre_mul_row (hZ : (Xᵀ * Z)ᵀ = Xᵀ * Z) (hZX : Xᵀ * Z * Xᵀ = Xᵀ) (A : Chain d) (N : ℕ) :
    pre X A N * (Xᵀ * Z) = pre X A N := by
  have h : X * (Xᵀ * Z) = X := by
    have := congrArg transpose hZX
    rwa [transpose_mul, transpose_transpose, hZ] at this
  rw [pre, Matrix.mul_assoc, h]

theorem loss_split (hZ : (Xᵀ * Z)ᵀ = Xᵀ * Z) (hZX : Xᵀ * Z * Xᵀ = Xᵀ) (W : Point (nPar d (L + 1))) :
    loss X Y W = 1 / 2 * ip (pre X (fac W) (L + 1) - Y * (Xᵀ * Z)) (pre X (fac W) (L + 1) - Y * (Xᵀ * Z)) +
      1 / 2 * ip (Y - Y * (Xᵀ * Z)) (Y - Y * (Xᵀ * Z)) := by
  have hPP : Xᵀ * Z * (Xᵀ * Z) = Xᵀ * Z := by rw [← Matrix.mul_assoc, hZX]
  have h1 : pre X (fac W) (L + 1) - Y = (pre X (fac W) (L + 1) - Y * (Xᵀ * Z)) - (Y - Y * (Xᵀ * Z)) := by abel
  have h2 : ip (pre X (fac W) (L + 1) - Y * (Xᵀ * Z)) (Y - Y * (Xᵀ * Z)) = 0 := by
    have h3 : pre X (fac W) (L + 1) - Y * (Xᵀ * Z) = (pre X (fac W) (L + 1) - Y) * (Xᵀ * Z) := by
      rw [Matrix.sub_mul, pre_mul_row hZ hZX]
    rw [h3, ip_mul_right, hZ, Matrix.sub_mul, Matrix.mul_assoc Y, hPP, sub_self, ip_zero_right]
  rw [loss, h1]
  generalize pre X (fac W) (L + 1) - Y * (Xᵀ * Z) = E at h2 ⊢
  generalize Y - Y * (Xᵀ * Z) = D at h2 ⊢
  rw [ip_sub_left, ip_sub_right, ip_sub_right, h2, ip_comm D E, h2]
  ring

/-- The three estimates for `E = T - Y P`, where `P` is the projection onto the row space of `X`. -/
theorem approx_eqs (hZ : (Xᵀ * Z)ᵀ = Xᵀ * Z) (hZX : Xᵀ * Z * Xᵀ = Xᵀ) {K : ℝ}
    {W : Point (nPar d (L + 1))} (hW : ∀ i < L + 1, fn (fac W i) ≤ K) :
    fn ((pre X (fac W) (L + 1) - Y * (Xᵀ * Z)) * (pre X (fac W) (L + 1))ᵀ) ≤
        ‖gradient (loss X Y) W‖ * K ∧
      fn ((pre X (fac W) (L + 1))ᵀ * (pre X (fac W) (L + 1) - Y * (Xᵀ * Z))) ≤
        fn X * K * ‖gradient (loss X Y) W‖ * fn Z ∧
      fn ((pre X (fac W) (L + 1) - Y * (Xᵀ * Z)) *
        ((pre X (fac W) (L + 1))ᵀ * (pre X (fac W) (L + 1) - Y * (Xᵀ * Z))) ^ L) ≤
          ‖gradient (loss X Y) W‖ ^ (L + 1) * fn Z := by
  obtain ⟨T, hT⟩ : ∃ T, T = pre X (fac W) (L + 1) := ⟨_, rfl⟩
  have hTP : T * (Xᵀ * Z) = T := by rw [hT]; exact pre_mul_row hZ hZX _ _
  have hPT : Xᵀ * Z * Tᵀ = Tᵀ := by
    have := congrArg transpose hTP
    rwa [transpose_mul, hZ] at this
  have hE : T - Y * (Xᵀ * Z) = (T - Y) * (Xᵀ * Z) := by rw [Matrix.sub_mul, hTP]
  have hG : ∀ i < L + 1, fn (gradFac X Y (fac W) i) ≤ ‖gradient (loss X Y) W‖ := fun i hi =>
    fn_gradFac_le W hi
  rw [← hT, hE]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (T - Y) * (Xᵀ * Z) * Tᵀ = gradFac X Y (fac W) L * (fac W L)ᵀ := by
      rw [Matrix.mul_assoc, hPT, gradFac, suf_self, transpose_one, Matrix.one_mul, ← hT, Matrix.mul_assoc,
        ← transpose_mul, ← pre_succ, ← hT]
    rw [h1]
    exact fn_mul_le_of_le (hG L (Nat.lt_succ_self L)) (by rw [fn_transpose]; exact hW L (Nat.lt_succ_self L))
  · have h1 : Tᵀ * ((T - Y) * (Xᵀ * Z)) = Xᵀ * (fac W 0)ᵀ * gradFac X Y (fac W) 0 * Z := by
      have h2 : Tᵀ = Xᵀ * (fac W 0)ᵀ * (suf (L + 1) (fac W) 1)ᵀ := by
        rw [hT, ← suf_mul_pre (Nat.zero_le (L + 1)), pre_zero, suf_first (Nat.succ_pos L), transpose_mul,
          transpose_mul, Matrix.mul_assoc]
      rw [gradFac, pre_zero, ← hT]
      conv_lhs => rw [h2]
      simp only [Matrix.mul_assoc]
    rw [h1]
    exact fn_mul_le_of_le (fn_mul_le_of_le (fn_mul_le_of_le (fn_transpose X).le
      (by rw [fn_transpose]; exact hW 0 (Nat.succ_pos L))) (hG 0 (Nat.succ_pos L))) le_rfl
  · have h1 : ∀ k : ℕ, (T - Y) * (Xᵀ * Z) * (Tᵀ * ((T - Y) * (Xᵀ * Z))) ^ k =
        (T - Y) * (Tᵀ * (T - Y)) ^ k * (Xᵀ * Z) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ]
        calc (T - Y) * (Tᵀ * (T - Y)) ^ k * (Xᵀ * Z) * (Tᵀ * ((T - Y) * (Xᵀ * Z)))
            = (T - Y) * (Tᵀ * (T - Y)) ^ k * (Xᵀ * Z * Tᵀ) * ((T - Y) * (Xᵀ * Z)) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hPT]; simp only [Matrix.mul_assoc]
    have h2 := seg_gradFac (X := X) (Y := Y) (A := fac W) (k := L) le_rfl
    rw [suf_self, transpose_one, Matrix.one_mul, ← hT] at h2
    rw [h1, ← Matrix.mul_assoc, ← h2]
    exact fn_mul_le_of_le (fn_seg_le (norm_nonneg _) hG le_rfl) le_rfl

/-- The loss is close to a finite set of values wherever its gradient is small. -/
theorem loss_near_values (hL : 1 ≤ L) (X : Matrix (Fin (d 0)) (Fin p) ℝ)
    (Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ 𝒱 : Set ℝ, 𝒱.Finite ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℝ, 0 < k ∧ ∀ W : Point (nPar d (L + 1)),
      (∀ i < L + 1, fn (fac W i) ≤ K) → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        u ^ (2 * L + 1) = k * ‖gradient (loss X Y) W‖ →
          ∃ ν ∈ 𝒱, |loss X Y W - ν| ≤ C * u ^ (2 * L + 2) := by
  obtain ⟨Z, hZ, hZX⟩ := exists_column_projection Xᵀ
  obtain ⟨P, hP⟩ : ∃ P, P = Xᵀ * Z := ⟨_, rfl⟩
  obtain ⟨𝒱, h𝒱, C, hC, H⟩ := critical_value_estimate (dil_transpose (Y * P)) hL (2 * (K ^ (L + 1) * fn X))
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = K + fn X * K * fn Z := ⟨_, rfl⟩
  have hX := fn_nonneg X
  have hZ0 := fn_nonneg Z
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; positivity
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 1 + a₁ + 2 * fn Z := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by rw [hk]; linarith
  refine ⟨(fun ν => 1 / 2 * ν + 1 / 2 * ip (Y - Y * P) (Y - Y * P)) '' 𝒱, h𝒱.image _, 1 / 2 * C,
    by positivity, k, by linarith, fun W hW u hu0 hu1 hu => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, T = pre X (fac W) (L + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = ‖gradient (loss X Y) W‖ := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := hg ▸ norm_nonneg _
  obtain ⟨e1, e2, e3⟩ := approx_eqs (Y := Y) hZ hZX hW
  rw [← hP, ← hT, ← hg] at e1 e2 e3
  rw [← hg] at hu
  have hTb : fn (dil T) ≤ 2 * (K ^ (L + 1) * fn X) := by
    refine (fn_dil_le T).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    rw [hT, pre]
    exact fn_mul_le_of_le (fn_seg_le hK hW le_rfl) le_rfl
  obtain ⟨ν, hν, hν'⟩ := H (dil T) (dil_transpose T) hTb u hu0 hu1 (by
      rw [dil_sub, hu]
      refine (fn_dil_first _ _).trans ((add_le_add e1 e2).trans ?_)
      calc g * K + fn X * K * g * fn Z = a₁ * g := by rw [ha₁]; ring
        _ ≤ k * g := mul_le_mul_of_nonneg_right (by rw [hk]; linarith) hg0) (by
      rw [dil_sub, hu]
      refine (fn_dil_chain _ _ _).trans ((mul_le_mul_of_nonneg_left e3 two_pos.le).trans ?_)
      rw [mul_pow]
      calc 2 * (g ^ (L + 1) * fn Z) = 2 * fn Z * g ^ (L + 1) := by ring
        _ ≤ k ^ (L + 1) * g ^ (L + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hg0 _)
            exact (by rw [hk]; linarith : 2 * fn Z ≤ k).trans (le_self_pow₀ hk1 (Nat.succ_ne_zero L)))
  refine ⟨1 / 2 * ν + 1 / 2 * ip (Y - Y * P) (Y - Y * P), ⟨ν, hν, rfl⟩, ?_⟩
  have e4 := loss_split (Y := Y) hZ hZX W
  rw [← hP, ← hT] at e4
  rw [dil_sub, ip_dil] at hν'
  have e5 : loss X Y W - (1 / 2 * ν + 1 / 2 * ip (Y - Y * P) (Y - Y * P)) =
      1 / 2 * (1 / 2 * (2 * ip (T - Y * P) (T - Y * P)) - ν) := by rw [e4]; ring
  rw [e5, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left hν' (by norm_num)

/-- **The gradient inequality.** At every critical point of the loss of a network of depth `N ≥ 2`
the Łojasiewicz inequality holds with the exponent `1 - 1/(2N)`. Here `N = L + 1`. -/
theorem gradient_inequality_general (hL : 1 ≤ L) (X : Matrix (Fin (d 0)) (Fin p) ℝ)
    (Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ) {Wc : Point (nPar d (L + 1))}
    (hcrit : gradient (loss X Y) Wc = 0) : ∃ c > 0, ∀ᶠ W in 𝓝 Wc,
      c * |loss X Y W - loss X Y Wc| ^ (((2 * L + 1 : ℕ) : ℝ) / ((2 * L + 2 : ℕ) : ℝ)) ≤ ‖gradient (loss X Y) W‖ := by
  have hF := analytic_loss (X := X) (Y := Y)
  -- a bound for the factors near the critical point
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ W in 𝓝 Wc, ∀ i < L + 1, fn (fac W i) ≤ K := by
    refine ⟨‖Wc‖ + 1, by positivity, ?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const (lt_add_one ‖Wc‖)] with W hW i hi
    refine (Real.sqrt_le_iff.2 ⟨norm_nonneg W, ?_⟩).trans hW.le
    conv_rhs => rw [← vec_fac W]
    rw [← real_inner_self_eq_norm_sq, inner_vec]
    exact Finset.single_le_sum (f := fun i : Fin (L + 1) => ip (fac W i) (fac W i))
      (fun i _ => ip_self_nonneg _) (Finset.mem_univ (⟨i, hi⟩ : Fin (L + 1)))
  obtain ⟨𝒱, h𝒱, C, hC, k, hk, H⟩ := loss_near_values hL X Y K hK0
  -- the values different from the critical value have a positive distance
  obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ ν ∈ 𝒱, |loss X Y Wc - ν| < ε → ν = loss X Y Wc := by
    have h1 : IsClosed (𝒱 \ {loss X Y Wc}) := (h𝒱.subset sdiff_subset).isClosed
    have h2 : loss X Y Wc ∈ (𝒱 \ {loss X Y Wc})ᶜ := fun h => h.2 rfl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h1.isOpen_compl _ h2
    refine ⟨ε, hε, fun ν hν hd => ?_⟩
    by_contra hne
    refine hball (show ν ∈ Metric.ball (loss X Y Wc) ε from ?_) ⟨hν, hne⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]; exact hd
  -- the parameter `u`
  have hodd : 2 * L + 1 ≠ 0 := by omega
  let v : Point (nPar d (L + 1)) → ℝ := fun W => (k * ‖gradient (loss X Y) W‖) ^ (((2 * L + 1 : ℕ) : ℝ)⁻¹)
  have hv0 : ∀ W, 0 ≤ v W := fun W => Real.rpow_nonneg (by positivity) _
  have hvp : ∀ W, v W ^ (2 * L + 1) = k * ‖gradient (loss X Y) W‖ := fun W =>
    Real.rpow_inv_natCast_pow (by positivity) hodd
  have hvlim : Tendsto v (𝓝 Wc) (𝓝 0) := by
    have h1 : Tendsto (fun W => k * ‖gradient (loss X Y) W‖) (𝓝 Wc) (𝓝 0) := by
      have := ((analytic_gradient hF Wc (mem_univ _)).continuousAt.norm.tendsto).const_mul k
      rwa [hcrit, norm_zero, mul_zero] at this
    have h2 := h1.rpow_const (p := ((2 * L + 1 : ℕ) : ℝ)⁻¹) (Or.inr (by positivity))
    rwa [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hodd))] at h2
  have hlim1 : Tendsto (fun W => |loss X Y W - loss X Y Wc|) (𝓝 Wc) (𝓝 0) := by
    simpa using ((hF Wc (mem_univ _)).continuousAt.tendsto.sub_const (loss X Y Wc)).abs
  have hlim2 : Tendsto (fun W => C * v W ^ (2 * L + 2)) (𝓝 Wc) (𝓝 0) := by
    simpa using (hvlim.pow (2 * L + 2)).const_mul C
  -- the estimate near the critical point
  have hmain : ∀ᶠ W in 𝓝 Wc, |loss X Y W - loss X Y Wc| ≤ C * v W ^ (2 * L + 2) := by
    filter_upwards [hK, hvlim.eventually_le_const one_pos, hlim1.eventually_lt_const (half_pos hε),
      hlim2.eventually_lt_const (half_pos hε)] with W h1 h2 h3 h4
    obtain ⟨ν, hν, hν'⟩ := H W h1 (v W) (hv0 W) h2 (hvp W)
    have h5 : ν = loss X Y Wc := hsep ν hν (by
      calc |loss X Y Wc - ν| = |(loss X Y Wc - loss X Y W) + (loss X Y W - ν)| := by congr 1; ring
        _ ≤ |loss X Y Wc - loss X Y W| + |loss X Y W - ν| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := by
            rw [abs_sub_comm (loss X Y Wc)]; exact add_lt_add h3 (hν'.trans_lt h4)
        _ = ε := add_halves ε)
    rwa [h5] at hν'
  -- the exponent
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (2 * L + 1 : ℕ) / (2 * L + 2 : ℕ) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hpow : ∀ W, (v W ^ (2 * L + 2)) ^ θ = k * ‖gradient (loss X Y) W‖ := fun W => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hv0 W), hθ, mul_div_cancel₀ _ (by positivity), Real.rpow_natCast,
      hvp]
  rw [← hθ]
  refine ⟨((C + 1) ^ θ * k)⁻¹, by positivity, ?_⟩
  · filter_upwards [hmain] with W hW
    have h1 : |loss X Y W - loss X Y Wc| ^ θ ≤ (C + 1) ^ θ * (k * ‖gradient (loss X Y) W‖) := by
      rw [← hpow, ← Real.mul_rpow (by positivity) (pow_nonneg (hv0 W) _)]
      refine Real.rpow_le_rpow (abs_nonneg _) (hW.trans ?_) hθ0.le
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (hv0 W) _)
    rw [inv_mul_le_iff₀ (by positivity)]
    calc |loss X Y W - loss X Y Wc| ^ θ ≤ _ := h1
      _ = _ := by ring

/-- The Łojasiewicz inequality in the form that Theorem B uses. -/
theorem lojasiewicz_loss (hL : 1 ≤ L) (X : Matrix (Fin (d 0)) (Fin p) ℝ)
    (Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ) {Wc : Point (nPar d (L + 1))}
    (hcrit : gradient (loss X Y) Wc = 0) : LojasiewiczAt (loss X Y) Wc := by
  obtain ⟨c, hc, h⟩ := gradient_inequality_general hL X Y hcrit
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨c, hc, _, ⟨?_, ?_⟩, h⟩
  · rw [lt_div_iff₀ (by positivity)]; push_cast; linarith
  · rw [div_lt_one (by positivity)]; push_cast; linarith


end network

end LinearFlow
