module

public import LinearFlow.Chart.Blocks

/-!
# The residual coordinates `Z`

In the proof of Lemma 8.1 the residual factors `Z_i` are the lower right blocks of the factors in moving
bases. Here they are written with the idempotents `p i` of `Network/Frame.lean`:
`Z i = G(i+1)⁻¹ D(i+1) p(i+1) A i p(i) E(i)` with constant matrices `D i`, `E i` and `G i = D i p(i) E i`. Their
product is the Schur complement `Q` of (8.3).
-/

@[expose] public section


open Matrix

noncomputable section
namespace LinearFlow

/-- An idempotent `1 - J L` of corank `r` is recovered from its compression. -/
theorem proj_of_square {d r b : ℕ} (hd : d = r + b) {J : Matrix (Fin d) (Fin r) ℝ} {L : Matrix (Fin r) (Fin d) ℝ}
    (hLJ : L * J = 1) {E : Matrix (Fin d) (Fin b) ℝ} {D : Matrix (Fin b) (Fin d) ℝ}
    (hG : (D * (1 - J * L) * E).det ≠ 0) :
    (1 - J * L) * E * (D * (1 - J * L) * E)⁻¹ * (D * (1 - J * L)) = 1 - J * L := by
  set P := 1 - J * L with hP
  set G := D * P * E with hGdef
  have hLP : L * P = 0 := by rw [hP, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hLJ, Matrix.one_mul, sub_self]
  have hPJ : P * J = 0 := by rw [hP, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hLJ, Matrix.mul_one, sub_self]
  have hPP : P * P = P := by
    conv_lhs => rw [hP, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← hP, hLP, Matrix.mul_zero, sub_zero]
  have hGG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG)
  -- a square matrix with a left inverse
  let B : Matrix (Fin d) (Fin r ⊕ Fin b) ℝ := Matrix.fromCols J (P * E)
  let B' : Matrix (Fin r ⊕ Fin b) (Fin d) ℝ := Matrix.fromRows L (G⁻¹ * (D * P))
  have h1 : B' * B = 1 := by
    rw [Matrix.fromRows_mul_fromCols, hLJ]
    have e1 : L * (P * E) = 0 := by rw [← Matrix.mul_assoc, hLP, Matrix.zero_mul]
    have e2 : G⁻¹ * (D * P) * J = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hPJ, Matrix.mul_zero, Matrix.mul_zero]
    have e3 : G⁻¹ * (D * P) * (P * E) = 1 := by
      calc G⁻¹ * (D * P) * (P * E) = G⁻¹ * (D * (P * P) * E) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hPP]; exact hGG
    rw [e1, e2, e3, Matrix.fromBlocks_one]
  let e : Fin d ≃ Fin r ⊕ Fin b := (finCongr hd).trans finSumFinEquiv.symm
  have h2 : B'.submatrix e id * B.submatrix id e = 1 := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, h1, Matrix.submatrix_one_equiv]
  have h3 : B.submatrix id e * B'.submatrix e id = 1 := mul_eq_one_comm.1 h2
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, Matrix.fromCols_mul_fromRows] at h3
  have h4 : P * E * (G⁻¹ * (D * P)) = 1 - J * L := by rw [← h3]; abel
  rw [Matrix.mul_assoc (P * E), h4, hP]

/-- At a fixed point a complementary basis exists. -/
theorem exists_complement {d r b : ℕ} (hd : d = r + b) {J : Matrix (Fin d) (Fin r) ℝ} {L : Matrix (Fin r) (Fin d) ℝ}
    (hLJ : L * J = 1) : ∃ (E : Matrix (Fin d) (Fin b) ℝ) (D : Matrix (Fin b) (Fin d) ℝ), D * (1 - J * L) * E = 1 := by
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ) := L.mulVecLin
  have hf : Function.Surjective f := fun c => ⟨J *ᵥ c, by
    show L *ᵥ (J *ᵥ c) = c
    rw [Matrix.mulVec_mulVec, hLJ, Matrix.one_mulVec]⟩
  have hfin : Module.finrank ℝ (LinearMap.ker f) = b := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 hf, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at h
    omega
  let β : Module.Basis (Fin b) ℝ (LinearMap.ker f) := Module.finBasisOfFinrankEq ℝ _ hfin
  let E : Matrix (Fin d) (Fin b) ℝ := Matrix.of fun i j => (β j : Fin d → ℝ) i
  have hEv : ∀ y, E *ᵥ y = ((∑ j, y j • β j : LinearMap.ker f) : Fin d → ℝ) := by
    intro y
    ext i
    simp only [E, Matrix.mulVec, dotProduct, Matrix.of_apply, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hLE : L * E = 0 := by
    rw [← Matrix.mulVec_injective.eq_iff]
    funext y
    rw [← Matrix.mulVec_mulVec, hEv, Matrix.zero_mulVec]
    exact (∑ j, y j • β j : LinearMap.ker f).2
  -- the matrix `[J E]` is injective
  let B : Matrix (Fin d) (Fin r ⊕ Fin b) ℝ := Matrix.fromCols J E
  have hB : Function.Injective B.mulVecLin := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h1 : J *ᵥ (x ∘ Sum.inl) + E *ᵥ (x ∘ Sum.inr) = 0 := by
      have : B *ᵥ x = 0 := hx
      rwa [Matrix.fromCols_mulVec] at this
    have h2 : x ∘ Sum.inl = 0 := by
      have h3 := congrArg (L *ᵥ ·) h1
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hLJ, hLE, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
        Matrix.mulVec_zero] at h3
      exact h3
    have h4 : x ∘ Sum.inr = 0 := by
      rw [h2, Matrix.mulVec_zero, zero_add, hEv] at h1
      have h5 : (∑ j, (x ∘ Sum.inr) j • β j : LinearMap.ker f) = 0 := Subtype.ext h1
      exact funext fun j => Fintype.linearIndependent_iff.1 β.linearIndependent _ h5 j
    funext i
    rcases i with i | i
    · exact congrFun h2 i
    · exact congrFun h4 i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective B.mulVecLin (LinearMap.ker_eq_bot.2 hB)
  let B' : Matrix (Fin r ⊕ Fin b) (Fin d) ℝ := LinearMap.toMatrix' g
  have hBB : B' * B = 1 := by
    rw [← Matrix.mulVec_injective.eq_iff]
    funext x
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    show LinearMap.toMatrix' g *ᵥ (B *ᵥ x) = x
    rw [LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hg x
  have hD : B'.toRows₂ * J = 0 ∧ B'.toRows₂ * E = 1 := by
    have h1 : B' = Matrix.fromRows B'.toRows₁ B'.toRows₂ := (Matrix.fromRows_toRows B').symm
    rw [h1, Matrix.fromRows_mul_fromCols, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at hBB
    exact ⟨hBB.2.2.1, hBB.2.2.2⟩
  refine ⟨E, B'.toRows₂, ?_⟩
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hD.1, Matrix.zero_mul, sub_zero, hD.2]

end LinearFlow
