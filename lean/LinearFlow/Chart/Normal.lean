module

public import LinearFlow.Chart.Independent

/-!
# The normal form for the network without data matrix

`G W = (φ W, Z W)` is an analytic map near the critical point with surjective derivative there, and
`F = ½ |φ|² + ½ |Z_N ⋯ Z_1 - M_⊥|²` near this point.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient

noncomputable section
namespace LinearFlow

/-- Coordinates on a finite-dimensional subspace, extended linearly to the whole space. -/
theorem exists_coords {H : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] (K : Submodule ℝ H) :
    ∃ (m : ℕ) (β : Fin m → H) (ℓ : H →ₗ[ℝ] (Fin m → ℝ)), (∀ a, β a ∈ K) ∧ (∀ x ∈ K, ∑ a, ℓ x a • β a = x) ∧
      ∀ y : Fin m → ℝ, ℓ (∑ a, y a • β a) = y := by
  let e := Module.finBasis ℝ K
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective K.subtype K.ker_subtype
  have hp' : ∀ x : K, p x = x := fun x => LinearMap.congr_fun hp x
  refine ⟨_, fun a => e a, e.equivFun.toLinearMap ∘ₗ p, fun a => (e a).2, fun x hx => ?_, fun y => ?_⟩
  · have h1 : p x = ⟨x, hx⟩ := hp' ⟨x, hx⟩
    have h2 := e.sum_equivFun ⟨x, hx⟩
    have h3 := congrArg (fun z : K => (z : H)) h2
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h3
    show ∑ a, e.equivFun (p x) a • (e a : H) = x
    rw [h1]; exact h3
  · have h1 : (∑ a, y a • (e a : H)) = ((∑ a, y a • e a : K) : H) := by simp
    show e.equivFun (p (∑ a, y a • (e a : H))) = y
    rw [h1, hp']
    funext a
    have := congrFun (e.equivFun.apply_symm_apply y) a
    rwa [e.equivFun_symm_apply] at this

variable {d b : ℕ → ℕ} {L r : ℕ} {U : Matrix (Fin (d (L + 1))) (Fin r ⊕ Fin (b (L + 1))) ℝ}
  {V : Matrix (Fin (d 0)) (Fin r ⊕ Fin (b 0)) ℝ} {σ : Fin r → ℝ} {s : ℕ → ℝ}

/-- The loss in the bases of (7.4). -/
theorem loss_tb (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1)
    (W : Point (nPar d (L + 1))) : loss (N := L + 1) 1 (U * blk (b (L + 1)) (b 0) σ s * Vᵀ) W =
      1 / 2 * ip (tb U V W - blk (b (L + 1)) (b 0) σ s) (tb U V W - blk (b (L + 1)) (b 0) σ s) := by
  have h1 : pre 1 (fac W) (L + 1) - U * blk (b (L + 1)) (b 0) σ s * Vᵀ =
      U * (tb U V W - blk (b (L + 1)) (b 0) σ s) * Vᵀ := by
    rw [pre_one, Matrix.mul_sub, Matrix.sub_mul, tb]
    congr 1
    calc seg (fac W) 0 (L + 1) = (U * Uᵀ) * seg (fac W) 0 (L + 1) * (V * Vᵀ) := by
          rw [hU', hV', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [loss, h1, ip_orth hU hV]

/-- The rank of a block diagonal matrix with an invertible block: if it equals the size of this block, the
other block vanishes. -/
theorem eq_zero_of_rank {bo bi : ℕ} (hσ : ∀ i, 0 < σ i) {Q : Matrix (Fin bo) (Fin bi) ℝ}
    (h : (Matrix.fromBlocks (Matrix.diagonal σ) 0 0 Q).rank = r) : Q = 0 := by
  let B := Matrix.fromBlocks (Matrix.diagonal σ) 0 0 Q
  -- the first `r` columns span the column space
  let f : (Fin r → ℝ) →ₗ[ℝ] (Fin r ⊕ Fin bo → ℝ) := (Matrix.fromBlocks (Matrix.diagonal σ) 0 0 Q).toCols₁.mulVecLin
  have hf : ∀ x, f x = Sum.elim (fun i => σ i * x i) 0 := by
    intro x
    funext i
    show (Matrix.fromBlocks (Matrix.diagonal σ) 0 0 Q).toCols₁.mulVec x i = _
    rcases i with i | i
    · simp [Matrix.toCols₁, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    · simp [Matrix.toCols₁, Matrix.mulVec, dotProduct]
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => funext fun i => ?_
    have := congrFun hx (Sum.inl i)
    rw [hf] at this
    exact (mul_eq_zero.1 this).resolve_left (hσ i).ne'
  have hle : LinearMap.range f ≤ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Sum.elim x 0, ?_⟩
    show B.mulVec (Sum.elim x 0) = f x
    rw [hf]
    funext i
    rcases i with i | i
    · simp [B, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    · simp [B, Matrix.mulVec, dotProduct]
  have heq : LinearMap.range f = LinearMap.range B.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact ((Matrix.finrank_range_mulVecLin _).trans h).symm
  ext i j
  have h1 : B.mulVec (Pi.single (Sum.inr j) 1) ∈ LinearMap.range f := by
    rw [heq]; exact ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := h1
  have h2 := congrFun hx (Sum.inr i)
  rw [hf] at h2
  simp only [Sum.elim_inr, Pi.zero_apply, Matrix.mulVec_single_one] at h2
  exact h2.symm

variable {E : ∀ i, Matrix (Fin (d i)) (Fin (b i)) ℝ} {D : ∀ i, Matrix (Fin (b i)) (Fin (d i)) ℝ}

/-- The fitted part of the rotated product lies in the slice. -/
theorem cut_mem_slice (hL : 1 ≤ L) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {z : Point (nPar d (L + 1)) × (Fin r × Fin (b 0) → ℝ)} (hz : slc U V σ s z = 0) :
    cut r (b (L + 1)) (b 0) (tb U V (rho U V σ s z) - blk₀ (b (L + 1)) (b 0) σ) ∈ slice (b (L + 1)) (b 0) σ s := by
  refine ⟨fun i j => rfl, fun i j h => ?_⟩
  have h1 := congrFun hz (i, ⟨j, h.1⟩)
  rw [slc_tie (q := (i, ⟨j, h.1⟩)) h, ← tb_rho hL hU hV] at h1
  show (tb U V (rho U V σ s z) - blk₀ (b (L + 1)) (b 0) σ) (Sum.inr ⟨j, h.2.1⟩) (Sum.inl i) +
    (tb U V (rho U V σ s z) - blk₀ (b (L + 1)) (b 0) σ) (Sum.inl i) (Sum.inr ⟨j, h.1⟩) = 0
  rw [Matrix.sub_apply, Matrix.sub_apply]
  have e1 : blk₀ (b (L + 1)) (b 0) σ (Sum.inr ⟨j, h.2.1⟩) (Sum.inl i) = 0 := rfl
  have e2 : blk₀ (b (L + 1)) (b 0) σ (Sum.inl i) (Sum.inr ⟨j, h.1⟩) = 0 := rfl
  rw [e1, e2, sub_zero, sub_zero]; exact h1

/-- The loss after a rotation into the slice: (8.4). -/
theorem loss_normal (hL : 1 ≤ L) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1)
    (hd : ∀ i ≤ L + 1, d i = r + b i) (hE0 : E 0 = V.toCols₂) (hEN : E (L + 1) = U.toCols₂)
    (hDN : D (L + 1) = U.toCols₂ᵀ) {z : Point (nPar d (L + 1)) × (Fin r × Fin (b 0) → ℝ)}
    (hG : ChartGood U V E D (rho U V σ s z)) :
    loss (N := L + 1) 1 (U * blk (b (L + 1)) (b 0) σ s * Vᵀ) z.1 =
      1 / 2 * bf (tb U V (rho U V σ s z)).toBlocks₁₁⁻¹
          (seg (fac (zmap U V E D (rho U V σ s z))) 0 (L + 1) - rdiag (b (L + 1)) (b 0) s)
          (tb U V (rho U V σ s z)).toBlocks₁₂
          (cut r (b (L + 1)) (b 0) (tb U V (rho U V σ s z) - blk₀ (b (L + 1)) (b 0) σ))
          (cut r (b (L + 1)) (b 0) (tb U V (rho U V σ s z) - blk₀ (b (L + 1)) (b 0) σ)) +
        loss (N := L + 1) 1 (rdiag (b (L + 1)) (b 0) s) (zmap U V E D (rho U V σ s z)) := by
  rw [loss_tb hU hU' hV hV', ← ip_rotT z.2, ← tb_rho hL hU hV,
    loss_blocks (tb U V (rho U V σ s z)) (cut r (b (L + 1)) (b 0) (tb U V (rho U V σ s z) - blk₀ (b (L + 1)) (b 0) σ))
      (seg (fac (zmap U V E D (rho U V σ s z))) 0 (L + 1)) ?_ ?_ ?_ ?_ (seg_zmap hU hV hd hE0 hEN hDN hG),
    loss, pre_one]
  · ring
  · show _ = Matrix.diagonal σ + ((tb U V (rho U V σ s z)).toBlocks₁₁ - Matrix.diagonal σ)
    abel
  · show _ = (tb U V (rho U V σ s z)).toBlocks₁₂ - 0
    rw [sub_zero]
  · show _ = (tb U V (rho U V σ s z)).toBlocks₂₁ - 0
    rw [sub_zero]
  · rfl

theorem rank_tb (hU' : U * Uᵀ = 1) (hV' : V * Vᵀ = 1) (W : Point (nPar d (L + 1))) :
    (tb U V W).rank = (seg (fac W) 0 (L + 1)).rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have h1 : seg (fac W) 0 (L + 1) = U * tb U V W * Vᵀ := by
      calc seg (fac W) 0 (L + 1) = (U * Uᵀ) * seg (fac W) 0 (L + 1) * (V * Vᵀ) := by
            rw [hU', hV', Matrix.one_mul, Matrix.mul_one]
        _ = _ := by rw [tb]; simp only [Matrix.mul_assoc]
    conv_lhs => rw [h1]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end LinearFlow
