module

public import LinearFlow.Network.FNorm
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Linear algebra for the gradient inequality

* The trace of a matrix is controlled by the norm of a power of the matrix.
* The trace of an almost idempotent symmetric matrix is almost an integer.
* A symmetric matrix can be cut into the parts that belong to large and to small eigenvalues.
* If a projection almost commutes with a symmetric matrix `M`, then `tr(M² P)` is close to an
  element of a fixed finite set.
-/

@[expose] public section


open Matrix

noncomputable section
namespace LinearFlow

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- An eigenvalue is at most the number of rows times the largest entry. -/
theorem eigen_le {𝕜 : Type*} [NormedField 𝕜] {M : Matrix n n 𝕜} {β : ℝ} (hβ : ∀ i j, ‖M i j‖ ≤ β)
    {v : n → 𝕜} (hv : v ≠ 0) {μ : 𝕜} (h : M *ᵥ v = μ • v) : ‖μ‖ ≤ Fintype.card n * β := by
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 hv
  have : Nonempty n := ⟨i₁⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖v i‖
  have hpos : 0 < ‖v i‖ := (norm_pos_iff.2 hi₁).trans_le (hi i₁)
  refine le_of_mul_le_mul_right ?_ hpos
  calc ‖μ‖ * ‖v i‖ = ‖(M *ᵥ v) i‖ := by rw [h, Pi.smul_apply, smul_eq_mul, norm_mul]
    _ ≤ ∑ j, ‖M i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : n, β * ‖v i‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hβ i j) (hi j) (norm_nonneg _) ((norm_nonneg _).trans (hβ i j))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

theorem abs_entry_le {m k : Type*} [Fintype m] [Fintype k] (A : Matrix m k ℝ) (i : m) (j : k) :
    |A i j| ≤ fn A := by
  refine Real.abs_le_sqrt ?_
  rw [ip_eq_sum_prod]
  have := Finset.single_le_sum (f := fun z : m × k => A z.1 z.2 * A z.1 z.2)
    (fun z _ => mul_self_nonneg _) (Finset.mem_univ (i, j))
  simpa [sq] using this

omit [DecidableEq n] in
theorem abs_trace_le (A : Matrix n n ℝ) : |A.trace| ≤ Fintype.card n * fn A := by
  calc |A.trace| ≤ ∑ i, |A i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : n, fn A := Finset.sum_le_sum fun i _ => abs_entry_le A i i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The trace is controlled by the norm of a power. -/
theorem abs_trace_le_of_pow (B : Matrix n n ℝ) {N : ℕ} (hN : N ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : fn (B ^ N) ≤ c ^ N) : |B.trace| ≤ (Fintype.card n : ℝ) ^ 2 * c := by
  let B' : Matrix n n ℂ := B.map (algebraMap ℝ ℂ)
  have htr : B'.trace = (B.trace : ℂ) := by simp [B', Matrix.trace]
  have hpow : B' ^ N = (B ^ N).map (algebraMap ℝ ℂ) := (Matrix.map_pow B (algebraMap ℝ ℂ) N).symm
  have hroot : ∀ μ ∈ B'.charpoly.roots, ‖μ‖ ≤ Fintype.card n * c := by
    intro μ hμ
    have h1 : Polynomial.IsRoot B'.charpoly μ := (Polynomial.mem_roots'.1 hμ).2
    have h2 : (Matrix.scalar n μ - B').det = 0 := by
      rw [← Matrix.eval_charpoly]; exact h1
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h2
    have h3 : B' *ᵥ v = μ • v := by
      rw [Matrix.sub_mulVec, sub_eq_zero] at hv0
      rw [← hv0, Matrix.scalar_apply]
      ext i; simp [Matrix.mulVec_diagonal]
    have h4 : ∀ k : ℕ, B' ^ k *ᵥ v = μ ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
    have h5 := eigen_le (M := B' ^ N) (β := c ^ N) (fun i j => by
      rw [hpow, Matrix.map_apply]
      simpa using (abs_entry_le (B ^ N) i j).trans h) hv (h4 N)
    have hcard : (1:ℝ) ≤ Fintype.card n := by
      obtain ⟨i₁, -⟩ := Function.ne_iff.1 hv
      exact_mod_cast Fintype.card_pos_iff.2 ⟨i₁⟩
    rw [norm_pow] at h5
    refine le_of_pow_le_pow_left₀ hN (by positivity) (h5.trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hcard hN) (by positivity)
  have h1 : ‖B'.trace‖ ≤ (Fintype.card n : ℝ) * (Fintype.card n * c) := by
    rw [Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
    refine (norm_multiset_sum_le _).trans ?_
    refine (Multiset.sum_le_card_nsmul _ (Fintype.card n * c) ?_).trans ?_
    · intro y hy
      obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hy
      exact hroot μ hμ
    · rw [Multiset.card_map, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := Polynomial.card_roots' B'.charpoly
      rw [Matrix.charpoly_natDegree_eq_dim] at this
      exact_mod_cast this
  rw [htr, Complex.norm_real, Real.norm_eq_abs] at h1
  calc |B.trace| ≤ _ := h1
    _ = _ := by ring

/-- The trace of an almost idempotent symmetric matrix is almost an integer. -/
theorem near_integer {a : Matrix n n ℝ} (ha : aᵀ = a) :
    ∃ k : ℕ, k ≤ Fintype.card n ∧
      |a.trace - k| ≤ 2 * (Fintype.card n : ℝ) ^ 2 * fn (a - a * a) := by
  classical
  have hA : a.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact ha
  let α := hA.eigenvalues
  have htr : a.trace = ∑ i, α i := by simpa using hA.trace_eq_sum_eigenvalues
  have hα : ∀ i, |α i - α i * α i| ≤ Fintype.card n * fn (a - a * a) := by
    intro i
    have h1 : a *ᵥ ⇑(hA.eigenvectorBasis i) = α i • ⇑(hA.eigenvectorBasis i) :=
      hA.mulVec_eigenvectorBasis i
    have h2 : (a - a * a) *ᵥ ⇑(hA.eigenvectorBasis i) = (α i - α i * α i) • ⇑(hA.eigenvectorBasis i) := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul, sub_smul]
    have h3 : ⇑(hA.eigenvectorBasis i) ≠ 0 := fun h0 =>
      hA.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h0 j)
    have := eigen_le (fun i j => (Real.norm_eq_abs _).trans_le (abs_entry_le (a - a * a) i j)) h3 h2
    rwa [Real.norm_eq_abs] at this
  refine ⟨(Finset.univ.filter fun i => 1 / 2 ≤ α i).card, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_univ (α := n)).le
  have hk : (((Finset.univ.filter fun i => 1 / 2 ≤ α i).card : ℕ) : ℝ) =
      ∑ i, if 1 / 2 ≤ α i then (1:ℝ) else 0 := by
    rw [Finset.sum_boole]
  rw [htr, hk, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |α i - if 1 / 2 ≤ α i then (1:ℝ) else 0|
      ≤ ∑ _i : n, 2 * (Fintype.card n * fn (a - a * a)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hα i) two_pos.le)
        have e1 : α i - α i * α i = α i * (1 - α i) := by ring
        rw [e1, abs_mul]
        split_ifs with h
        · have h2 : 1 / 2 ≤ |α i| := h.trans (le_abs_self _)
          rw [abs_sub_comm (α i) 1]
          nlinarith [abs_nonneg (1 - α i)]
        · push Not at h
          have h2 : 1 / 2 ≤ |1 - α i| := by
            have : 1 / 2 ≤ 1 - α i := by linarith
            exact this.trans (le_abs_self _)
          rw [sub_zero]
          nlinarith [abs_nonneg (α i)]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Diagonalization by an orthogonal matrix. -/
theorem exists_diagonalization {T : Matrix n n ℝ} (hT : Tᵀ = T) :
    ∃ (U : Matrix n n ℝ) (a : n → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ T = U * diagonal a * Uᵀ := by
  have hA : T.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hT
  have hstar : star (hA.eigenvectorUnitary : Matrix n n ℝ) = (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨hA.eigenvectorUnitary, hA.eigenvalues, ?_, ?_, ?_⟩
  · rw [← hstar]; exact Unitary.coe_star_mul_self _
  · rw [← hstar]; exact Unitary.coe_mul_star_self _
  · conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, hstar]; rfl

omit [DecidableEq n] in
theorem fn_orth_left {m : Type*} [Fintype m] [DecidableEq n] {U : Matrix n n ℝ} (hU : Uᵀ * U = 1)
    (A : Matrix n m ℝ) : fn (U * A) = fn A := by
  rw [fn, fn, ip_mul_left, ← Matrix.mul_assoc, hU, Matrix.one_mul]

omit [DecidableEq n] in
theorem fn_orth_right {m : Type*} [Fintype m] [DecidableEq n] {U : Matrix n n ℝ} (hU : U * Uᵀ = 1)
    (A : Matrix m n ℝ) : fn (A * U) = fn A := by
  rw [fn, fn, ip_mul_right, Matrix.mul_assoc, hU, Matrix.mul_one]

omit [DecidableEq n] in
theorem fn_transpose {m : Type*} [Fintype m] (A : Matrix m n ℝ) : fn Aᵀ = fn A := by
  rw [fn, fn, ip_transpose]

theorem fn_diagonal_le {b : n → ℝ} {β : ℝ} (h : ∀ i, |b i| ≤ β) :
    fn (diagonal b) ≤ Fintype.card n * β := by
  refine (fn_le_sum _).trans ?_
  rw [Fintype.sum_prod_type]
  calc ∑ i, ∑ j, |diagonal b i j| = ∑ i, |b i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [diagonal_apply_eq]
        · intro j _ hj; rw [diagonal_apply_ne _ (Ne.symm hj), abs_zero]
        · simp
    _ ≤ ∑ _i : n, β := Finset.sum_le_sum fun i _ => h i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Spectral cut.** The projection onto the eigenvectors of `T` whose eigenvalues have modulus at
least `τ`, with an inverse of `T` on its range. -/
theorem exists_cut {T : Matrix n n ℝ} (hT : Tᵀ = T) {τ : ℝ} (hτ : 0 < τ) :
    ∃ P κ : Matrix n n ℝ, Pᵀ = P ∧ P * P = P ∧ T * P = P * T ∧ κ * T = P ∧ T * κ = P ∧
      fn κ ≤ Fintype.card n * τ⁻¹ ∧ fn (T * (1 - P)) ≤ Fintype.card n * τ := by
  classical
  obtain ⟨U, a, hU, hU', hTU⟩ := exists_diagonalization hT
  let D : (n → ℝ) → Matrix n n ℝ := fun b => U * diagonal b * Uᵀ
  have hmul : ∀ b c, D b * D c = D fun i => b i * c i := fun b c => by
    simp only [D]
    calc U * diagonal b * Uᵀ * (U * diagonal c * Uᵀ) = U * diagonal b * (Uᵀ * U) * diagonal c * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
  have htr : ∀ b, (D b)ᵀ = D b := fun b => by
    simp only [D, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hone : (1 : Matrix n n ℝ) = D 1 := by
    simp only [D]
    rw [show diagonal (1 : n → ℝ) = 1 from diagonal_one, Matrix.mul_one, hU']
  have hsub : ∀ b c, D b - D c = D fun i => b i - c i := fun b c => by
    simp only [D, ← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]
  have hfn : ∀ b β, (∀ i, |b i| ≤ β) → fn (D b) ≤ Fintype.card n * β := fun b β hb => by
    have h1 : fn (D b) = fn (diagonal b) := by
      simp only [D]
      rw [fn_orth_right (U := Uᵀ) (by rwa [Matrix.transpose_transpose]), fn_orth_left hU]
    rw [h1]; exact fn_diagonal_le hb
  have hT' : T = D a := hTU
  refine ⟨D fun i => if τ ≤ |a i| then 1 else 0, D fun i => if τ ≤ |a i| then (a i)⁻¹ else 0,
    htr _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul]; congr 1; funext i; split_ifs <;> simp
  · rw [hT', hmul, hmul]; congr 1; funext i; ring
  · rw [hT', hmul]; congr 1; funext i
    split_ifs with h
    · exact inv_mul_cancel₀ fun h0 => by rw [h0, abs_zero] at h; linarith
    · rw [zero_mul]
  · rw [hT', hmul]; congr 1; funext i
    split_ifs with h
    · exact mul_inv_cancel₀ fun h0 => by rw [h0, abs_zero] at h; linarith
    · rw [mul_zero]
  · refine hfn _ _ fun i => ?_
    split_ifs with h
    · rw [abs_inv]; exact inv_anti₀ hτ h
    · rw [abs_zero]; positivity
  · rw [hone, hsub, hT', hmul]
    refine hfn _ _ fun i => ?_
    simp only [Pi.one_apply]
    split_ifs with h
    · rw [sub_self, mul_zero, abs_zero]; exact hτ.le
    · push Not at h
      rw [sub_zero, mul_one]; exact h.le

/-- If a projection almost commutes with `M`, then `tr(M² P)` is close to a finite set. -/
theorem exists_finite_traces {M : Matrix n n ℝ} (hM : Mᵀ = M) :
    ∃ 𝒱 : Set ℝ, 𝒱.Finite ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Matrix n n ℝ, Pᵀ = P → P * P = P → ∀ e : ℝ,
      fn (M * P - P * M) ≤ e → ∃ ν ∈ 𝒱, |(M * M * P).trace - ν| ≤ C * e ^ 2 := by
  classical
  obtain ⟨U, m, hU, hU', hMU⟩ := exists_diagonalization hM
  -- the gap between different eigenvalues
  obtain ⟨γ, hγ, hgap⟩ : ∃ γ : ℝ, 0 < γ ∧ ∀ j k, m j ≠ m k → γ ≤ |m j - m k| := by
    let s : Finset (n × n) := Finset.univ.filter fun z => m z.1 ≠ m z.2
    rcases s.eq_empty_or_nonempty with hs | hs
    · refine ⟨1, one_pos, fun j k h => ?_⟩
      have : (j, k) ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
      rw [hs] at this; simp at this
    · obtain ⟨z, hz, hmin⟩ := s.exists_min_image (fun z => |m z.1 - m z.2|) hs
      refine ⟨|m z.1 - m z.2|, abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hz).2), fun j k h => ?_⟩
      exact hmin (j, k) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  let spec : Finset ℝ := Finset.univ.image m
  let val : (spec → Fin (Fintype.card n + 1)) → ℝ := fun k => ∑ μ : spec, (μ : ℝ) ^ 2 * (k μ : ℕ)
  let c₀ : ℝ := 2 * (Fintype.card n : ℝ) ^ 2 * ((Fintype.card n : ℝ) ^ 2 * (Fintype.card n * (γ⁻¹) ^ 2))
  refine ⟨Set.range val, Set.finite_range _, ∑ μ : spec, (μ : ℝ) ^ 2 * c₀, by positivity,
    fun P hP hPP e he => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R, R = Uᵀ * P * U := ⟨_, rfl⟩
  have hRt : Rᵀ = R := by
    rw [hR]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hP, Matrix.mul_assoc]
  have hRR : R * R = R := by
    rw [hR]
    calc Uᵀ * P * U * (Uᵀ * P * U) = Uᵀ * (P * (U * Uᵀ) * P) * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU', Matrix.mul_one, hPP]
  have hPR : P = U * R * Uᵀ := by
    rw [hR]
    calc P = (U * Uᵀ) * P * (U * Uᵀ) := by rw [hU', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  -- the entries between different eigenvalues are small
  have hcomm : diagonal m * R - R * diagonal m = Uᵀ * (M * P - P * M) * U := by
    rw [hMU, hR, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · calc diagonal m * (Uᵀ * P * U) = (Uᵀ * U) * diagonal m * (Uᵀ * P * U) := by
            rw [hU, Matrix.one_mul]
        _ = _ := by simp only [Matrix.mul_assoc]
    · calc Uᵀ * P * U * diagonal m = Uᵀ * P * U * diagonal m * (Uᵀ * U) := by
            rw [hU, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
  have hoff : ∀ j k, m j ≠ m k → |R j k| ≤ γ⁻¹ * e := by
    intro j k hjk
    have h1 : |(m j - m k) * R j k| ≤ e := by
      have h2 : (diagonal m * R - R * diagonal m) j k = (m j - m k) * R j k := by
        rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
      rw [← h2, hcomm]
      refine (abs_entry_le _ j k).trans ?_
      rw [fn_orth_right hU', fn_orth_left (U := Uᵀ) (by rwa [Matrix.transpose_transpose])]
      exact he
    rw [abs_mul] at h1
    rw [inv_mul_eq_div, le_div_iff₀ hγ, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hgap j k hjk) (abs_nonneg _)).trans h1
  -- the blocks
  have hblock : ∀ μ : spec, ∃ k : Fin (Fintype.card n + 1),
      |(∑ j : {j // m j = (μ : ℝ)}, R j j) - ((k : ℕ) : ℝ)| ≤ c₀ * e ^ 2 := by
    intro μ
    let a : Matrix {j // m j = (μ : ℝ)} {j // m j = (μ : ℝ)} ℝ := R.submatrix Subtype.val Subtype.val
    have hat : aᵀ = a := by ext i j; exact congrFun (congrFun hRt i) j
    obtain ⟨k, hk, hk'⟩ := near_integer hat
    have hcard : Fintype.card {j // m j = (μ : ℝ)} ≤ Fintype.card n := Fintype.card_subtype_le _
    refine ⟨⟨k, by omega⟩, hk'.trans ?_⟩
    have hent : ∀ i l, |(a - a * a) i l| ≤ Fintype.card n * (γ⁻¹ * e) ^ 2 := by
      intro i l
      have h1 : (a - a * a) i l = ∑ k ∈ Finset.univ.filter (fun k => ¬ m k = (μ : ℝ)), R i k * R k l := by
        have h2 : R i l = ∑ k, R i k * R k l := by
          conv_lhs => rw [← hRR]
          rfl
        have h3 : (a * a) i l = ∑ k ∈ Finset.univ.filter (fun k => m k = (μ : ℝ)), R i k * R k l := by
          rw [Matrix.mul_apply]
          exact (Finset.sum_subtype (Finset.univ.filter fun k => m k = (μ : ℝ)) (by simp)
            (fun k => R i k * R k l)).symm
        rw [Matrix.sub_apply, h3, show a i l = R i l from rfl, h2,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => m k = (μ : ℝ))]
        ring
      rw [h1]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.univ.filter (fun k => ¬ m k = (μ : ℝ)), |R i k * R k l|
          ≤ ∑ _k ∈ Finset.univ.filter (fun k => ¬ m k = (μ : ℝ)), (γ⁻¹ * e) ^ 2 := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk' := (Finset.mem_filter.1 hk).2
            rw [abs_mul, sq]
            have h2 := hoff i k (by rw [i.2]; exact Ne.symm hk')
            have h3 := hoff k l (by rw [l.2]; exact hk')
            exact mul_le_mul h2 h3 (abs_nonneg _) ((abs_nonneg _).trans h2)
        _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_univ (α := n)).le
    have hfn : fn (a - a * a) ≤ (Fintype.card n : ℝ) ^ 2 * (Fintype.card n * (γ⁻¹ * e) ^ 2) := by
      refine (fn_le_sum _).trans ?_
      calc ∑ z : {j // m j = (μ : ℝ)} × {j // m j = (μ : ℝ)}, |(a - a * a) z.1 z.2|
          ≤ ∑ _z : {j // m j = (μ : ℝ)} × {j // m j = (μ : ℝ)}, Fintype.card n * (γ⁻¹ * e) ^ 2 :=
            Finset.sum_le_sum fun z _ => hent _ _
        _ ≤ _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [sq]; push_cast
            exact mul_le_mul (by exact_mod_cast hcard) (by exact_mod_cast hcard) (by positivity) (by positivity)
    calc 2 * (Fintype.card {j // m j = (μ : ℝ)} : ℝ) ^ 2 * fn (a - a * a)
        ≤ 2 * (Fintype.card n : ℝ) ^ 2 * ((Fintype.card n : ℝ) ^ 2 * (Fintype.card n * (γ⁻¹ * e) ^ 2)) := by
          refine mul_le_mul ?_ hfn (fn_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcard) 2)
            two_pos.le
      _ = c₀ * e ^ 2 := by simp only [c₀]; ring
  choose k hk using hblock
  refine ⟨val k, ⟨k, rfl⟩, ?_⟩
  have htrace : (M * M * P).trace = ∑ μ : spec, (μ : ℝ) ^ 2 * ∑ j : {j // m j = (μ : ℝ)}, R j j := by
    have h1 : (M * M * P).trace = (diagonal m * diagonal m * R).trace := by
      have h2 : M * M * P = U * (diagonal m * diagonal m * R) * Uᵀ := by
        rw [hMU, hPR]
        calc U * diagonal m * Uᵀ * (U * diagonal m * Uᵀ) * (U * R * Uᵀ)
            = U * diagonal m * (Uᵀ * U) * diagonal m * (Uᵀ * U) * R * Uᵀ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      rw [h2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    have h3 : ∀ j, (diagonal m * diagonal m * R) j j = m j ^ 2 * R j j := by
      intro j
      rw [diagonal_mul_diagonal, Matrix.diagonal_mul, sq]
    rw [h1, Matrix.trace]
    simp only [Matrix.diag_apply, h3]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := spec) (g := m)
      (fun j _ => Finset.mem_image_of_mem m (Finset.mem_univ j)), ← Finset.sum_coe_sort spec]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, Finset.sum_subtype (Finset.univ.filter fun j => m j = (μ : ℝ)) (p := fun j => m j = (μ : ℝ))
      (by simp)]
    exact Finset.sum_congr rfl fun j _ => by rw [j.2]
  rw [htrace, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hk μ) (sq_nonneg _)

end LinearFlow
