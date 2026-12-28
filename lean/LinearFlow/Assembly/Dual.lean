module

public import LinearFlow.Pairs.Horizon
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The least singular value of `Ξ U_0 : ker A_0 → ℝ^ℓ`

The lower bound `ν` for the `ℓ` singular values is expressed through the adjoint. In this form
it is stable under small perturbations. It implies that the map is onto, that its kernel has
dimension `k₀ - ℓ`, and the inequality used in Lemma 5.4.
-/

@[expose] public section


open Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {n ℓ : ℕ} {blk : Fin n → ℕ} {A : Fin n → ℝ}

/-- `coordProj I` is an orthogonal projection. -/
theorem inner_coordProj (I : Set (Fin n)) (v w : Point n) : ⟪coordProj I v, w⟫ = ⟪coordProj I v, coordProj I w⟫ := by
  classical
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coordProj_apply, coordProj_apply]
  split_ifs <;> simp

theorem coordProj_of_mem {v : Point n} (hv : v ∈ kerSub blk A) : coordProj (kerSet blk A) v = v := by
  classical
  ext a
  rw [coordProj_apply]
  split_ifs with h
  · rfl
  · exact (hv a h).symm

/-- All `ℓ` singular values of `Ξ U_0 : ker A_0 → ℝ^ℓ` are at least `ν`. -/
def DualBound (blk : Fin n → ℕ) (A : Fin n → ℝ) (U : Fin n → Point n) (Ξ : Point n →L[ℝ] Point ℓ)
    (ν : ℝ) : Prop :=
  ∀ u : Point ℓ, ν * ‖u‖ ≤
    ‖coordProj (kerSet blk A) (ContinuousLinearMap.adjoint (Ξ.comp (zeroPartL blk U)) u)‖

variable {U : Fin n → Point n} {Ξ : Point n →L[ℝ] Point ℓ} {ν : ℝ}

/-- The map is onto, with a right inverse of norm at most `1/ν`. -/
theorem DualBound.exists_preimage (h : DualBound blk A U Ξ ν) (hν : 0 < ν) (u : Point ℓ) :
    ∃ v ∈ kerSub blk A, Ξ (zeroPart blk U v) = u ∧ ν * ‖v‖ ≤ ‖u‖ := by
  let Λ : Point n →L[ℝ] Point ℓ := Ξ.comp (zeroPartL blk U)
  let P := coordProj (kerSet blk A)
  let T : Point ℓ →L[ℝ] Point n := P.comp (ContinuousLinearMap.adjoint Λ)
  let Sop : Point ℓ →L[ℝ] Point ℓ := Λ.comp T
  have hquad : ∀ z, ⟪z, Sop z⟫ = ‖T z‖ ^ 2 := fun z => by
    show ⟪z, Λ (T z)⟫ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    show ⟪P (ContinuousLinearMap.adjoint Λ z), ContinuousLinearMap.adjoint Λ z⟫ = _
    rw [inner_coordProj, real_inner_self_eq_norm_sq]; rfl
  have hinj : Function.Injective (Sop : Point ℓ →ₗ[ℝ] Point ℓ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have hz' : Sop z = 0 := hz
    have h1 := hquad z
    rw [hz', inner_zero_right] at h1
    have h2 : ‖T z‖ = 0 := by simpa using h1.symm
    have h3 : ν * ‖z‖ ≤ ‖T z‖ := h z
    rw [h2] at h3
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg z])
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.1 hinj u
  have hz' : Λ (T z) = u := hz
  refine ⟨T z, coordProj_mem_kerSub _ _ _, hz', ?_⟩
  have h1 : ‖T z‖ ^ 2 ≤ ‖z‖ * ‖u‖ := by
    rw [← hquad z, show Sop z = u from hz']; exact real_inner_le_norm _ _
  have h2 : ν * ‖z‖ ≤ ‖T z‖ := h z
  rcases eq_or_lt_of_le (norm_nonneg (T z)) with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have h3 : ν * ‖T z‖ * ‖T z‖ ≤ ‖u‖ * ‖T z‖ := by
      calc ν * ‖T z‖ * ‖T z‖ = ν * ‖T z‖ ^ 2 := by ring
        _ ≤ ν * (‖z‖ * ‖u‖) := by gcongr
        _ = (ν * ‖z‖) * ‖u‖ := by ring
        _ ≤ ‖T z‖ * ‖u‖ := by gcongr
        _ = _ := mul_comm _ _
    exact le_of_mul_le_mul_right h3 h0

/-- The inequality used in (5.12). -/
theorem DualBound.sing (h : DualBound blk A U Ξ ν) (hν : 0 < ν) :
    ∀ v ∈ kerSub blk A, v ∈ (stripSub blk A U Ξ)ᗮ → ν * ‖v‖ ≤ ‖Ξ (zeroPart blk U v)‖ := by
  intro v hv hvo
  obtain ⟨v', hv', he, hb⟩ := h.exists_preimage hν (Ξ (zeroPart blk U v))
  refine le_trans ?_ hb
  have h1 : v' - v ∈ stripSub blk A U Ξ := by
    refine ⟨Submodule.sub_mem _ hv' hv, ?_⟩
    show Ξ (zeroPartL blk U (v' - v)) = 0
    rw [map_sub, map_sub, zeroPartL_apply, zeroPartL_apply, he, sub_self]
  have h2 : ⟪v' - v, v⟫ = 0 := (Submodule.mem_orthogonal _ _).1 hvo _ h1
  have h3 : ‖v‖ ^ 2 ≤ ‖v'‖ ^ 2 := by
    have h4 : v' = v + (v' - v) := by abel
    have h5 := norm_add_sq_real v (v' - v)
    rw [real_inner_comm, h2] at h5
    rw [← h4] at h5
    nlinarith [sq_nonneg ‖v' - v‖]
  exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq h3 (norm_nonneg _)) hν.le

/-- `ker A_0` has dimension `k₀`. -/
theorem finrank_kerSub (blk : Fin n → ℕ) (A : Fin n → ℝ) :
    Module.finrank ℝ (kerSub blk A) = (kerSet blk A).ncard := by
  classical
  let e : kerSub blk A ≃ₗ[ℝ] (kerSet blk A → ℝ) :=
    { toFun := fun v a => v.1 a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨toLp 2 fun a => if h : a ∈ kerSet blk A then f ⟨a, h⟩ else 0,
        fun a ha => by simp [ha]⟩
      left_inv := fun v => by
        ext a
        by_cases ha : a ∈ kerSet blk A
        · simp [ha]
        · simpa [ha] using (v.2 a ha).symm
      right_inv := fun f => by funext a; simp }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- The kernel of `Ξ U_0 : ker A_0 → ℝ^ℓ` has dimension `k₀ - ℓ`. -/
theorem DualBound.finrank_strip (h : DualBound blk A U Ξ ν) (hν : 0 < ν) :
    Module.finrank ℝ (stripSub blk A U Ξ) + ℓ = (kerSet blk A).ncard := by
  let Λ : kerSub blk A →ₗ[ℝ] Point ℓ :=
    ((Ξ.comp (zeroPartL blk U) : Point n →L[ℝ] Point ℓ) : Point n →ₗ[ℝ] Point ℓ).domRestrict _
  have hsurj : Function.Surjective Λ := fun u => by
    obtain ⟨v, hv, he, -⟩ := h.exists_preimage hν u
    exact ⟨⟨v, hv⟩, he⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker Λ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_euclideanSpace_fin, finrank_kerSub] at h1
  have h2 : stripSub blk A U Ξ = (LinearMap.ker Λ).map (kerSub blk A).subtype := by
    ext v
    constructor
    · rintro ⟨hv, hv'⟩
      exact ⟨⟨v, hv⟩, hv', rfl⟩
    · rintro ⟨⟨w, hw⟩, hw', rfl⟩
      exact ⟨hw, hw'⟩
  rw [h2, Submodule.finrank_map_subtype_eq]
  omega

/-- Stability of the bound. -/
theorem DualBound.perturb {U₀ : Fin n → Point n} {Ξ₀ : Point n →L[ℝ] Point ℓ} {ν₀ : ℝ}
    (h : DualBound blk A U₀ Ξ₀ ν₀)
    (hd : ‖Ξ.comp (zeroPartL blk U) - Ξ₀.comp (zeroPartL blk U₀)‖ ≤ ν₀ - ν) : DualBound blk A U Ξ ν := by
  intro u
  have h1 := h u
  set P := coordProj (kerSet blk A)
  set Λ := Ξ.comp (zeroPartL blk U)
  set Λ₀ := Ξ₀.comp (zeroPartL blk U₀)
  have h2 : ‖P (ContinuousLinearMap.adjoint Λ u) - P (ContinuousLinearMap.adjoint Λ₀ u)‖ ≤ (ν₀ - ν) * ‖u‖ := by
    rw [← map_sub]
    refine (norm_coordProj_le _ _).trans ?_
    have h3 : ContinuousLinearMap.adjoint Λ u - ContinuousLinearMap.adjoint Λ₀ u =
        ContinuousLinearMap.adjoint (Λ - Λ₀) u := by rw [map_sub]; rfl
    rw [h3]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    gcongr
  have h3 := norm_sub_norm_le (P (ContinuousLinearMap.adjoint Λ₀ u)) (P (ContinuousLinearMap.adjoint Λ u))
  rw [norm_sub_rev] at h3
  linarith

theorem norm_zeroPartL_le (hU : Orthonormal ℝ U) : ‖zeroPartL blk U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact norm_zeroPart_le hU y

theorem norm_zeroPartL_sub_le (U U₀ : Fin n → Point n) :
    ‖zeroPartL blk U - zeroPartL blk U₀‖ ≤ ∑ a, ‖U a - U₀ a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have h1 : (zeroPartL blk U - zeroPartL blk U₀) y =
      ∑ a, if blk a = 0 then y a • (U a - U₀ a) else 0 := by
    show zeroPart blk U y - zeroPart blk U₀ y = _
    rw [zeroPart, zeroPart, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [smul_sub]
    · simp
  rw [h1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  split_ifs
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y a) (norm_nonneg _)
  · rw [norm_zero]; positivity

theorem comp_zeroPartL_sub_le {U₀ : Fin n → Point n} (hU : Orthonormal ℝ U) (Ξ Ξ₀ : Point n →L[ℝ] Point ℓ) :
    ‖Ξ.comp (zeroPartL blk U) - Ξ₀.comp (zeroPartL blk U₀)‖ ≤
      ‖Ξ - Ξ₀‖ + ‖Ξ₀‖ * ∑ a, ‖U a - U₀ a‖ := by
  have h1 : Ξ.comp (zeroPartL blk U) - Ξ₀.comp (zeroPartL blk U₀) =
      (Ξ - Ξ₀).comp (zeroPartL blk U) + Ξ₀.comp (zeroPartL blk U - zeroPartL blk U₀) := by
    ext1 v; simp
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_zeroPartL_le hU)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_zeroPartL_sub_le U U₀) (norm_nonneg _)

/-- `ℓ` linear functionals as one map to `ℝ^ℓ`. -/
def toPointL (f : Fin ℓ → (Point n →L[ℝ] ℝ)) : Point n →L[ℝ] Point ℓ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ℓ => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi f)

@[simp] theorem toPointL_apply (f : Fin ℓ → (Point n →L[ℝ] ℝ)) (v : Point n) (i : Fin ℓ) :
    toPointL f v i = f i v := rfl

/-- Functionals that are linearly independent on `𝒩 = U_0(ker A_0)` have positive least
singular value there. -/
theorem exists_dualBound {f : Fin ℓ → (Point n →L[ℝ] ℝ)}
    (h : LinearIndependent ℝ fun i => ((f i : Point n →L[ℝ] ℝ) : Point n →ₗ[ℝ] ℝ).domRestrict
      (Submodule.span ℝ (U '' kerSet blk A))) :
    ∃ ν > 0, DualBound blk A U (toPointL f) ν := by
  classical
  let Λ : Point n →L[ℝ] Point ℓ := (toPointL f).comp (zeroPartL blk U)
  let T : Point ℓ →L[ℝ] Point n := (coordProj (kerSet blk A)).comp (ContinuousLinearMap.adjoint Λ)
  have hker : LinearMap.ker (T : Point ℓ →ₗ[ℝ] Point n) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have hu' : T u = 0 := hu
    -- the combination vanishes on the spanning vectors
    have h1 : ∀ a ∈ kerSet blk A, ∑ i, u i * f i (U a) = 0 := by
      intro a ha
      let v : Point n := EuclideanSpace.single a 1
      have hv : coordProj (kerSet blk A) v = v := by
        ext b
        rw [coordProj_apply]
        by_cases hb : b ∈ kerSet blk A
        · simp [hb]
        · have : b ≠ a := fun h => hb (h ▸ ha)
          simp [hb, v, this]
      have hz : zeroPart blk U v = U a := by
        rw [zeroPart, Finset.sum_eq_single a]
        · simp [v, ha.1]
        · intro b _ hb; simp [v, hb]
        · simp
      have h2 : ⟪u, Λ v⟫ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← hv, real_inner_comm, inner_coordProj]
        have : coordProj (kerSet blk A) (ContinuousLinearMap.adjoint Λ u) = 0 := hu'
        rw [this, inner_zero_right]
      have h3 : Λ v = toPointL f (U a) := by
        show toPointL f (zeroPart blk U v) = _
        rw [hz]
      rw [h3, PiLp.inner_apply] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    have h2 : ∑ i, u i • ((f i : Point n →L[ℝ] ℝ) : Point n →ₗ[ℝ] ℝ).domRestrict
        (Submodule.span ℝ (U '' kerSet blk A)) = 0 := by
      ext ⟨w, hw⟩
      have h3 : ∑ i, u i * f i w = 0 := by
        refine Submodule.span_induction (p := fun w _ => ∑ i, u i * f i w = 0) ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨a, ha, rfl⟩; exact h1 a ha
        · simp
        · intro w w' _ _ hw hw'
          simp only [map_add, mul_add, Finset.sum_add_distrib, hw, hw', add_zero]
        · intro r w _ hw
          simp only [map_smul, smul_eq_mul]
          have : ∑ i, u i * (r * f i w) = r * ∑ i, u i * f i w := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, hw, mul_zero]
      simpa using h3
    have h3 := Fintype.linearIndependent_iff.1 h (fun i => u i) h2
    ext i; exact h3 i
  obtain ⟨K, hK, hanti⟩ := LinearMap.exists_antilipschitzWith (T : Point ℓ →ₗ[ℝ] Point n) hker
  refine ⟨(K:ℝ)⁻¹, by positivity, fun u => ?_⟩
  have h1 := hanti.le_mul_dist u 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h1
  rw [inv_mul_le_iff₀ (by exact_mod_cast hK)]
  exact h1

end LinearFlow
