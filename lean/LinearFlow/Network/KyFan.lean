module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic.Linarith

/-!
# A trace inequality

If a linear map `f` is at least as large on a subspace `E` as on the orthogonal complement of `E`
in a larger subspace `R`, and `f` maps these two spaces to orthogonal spaces, then `E` maximizes
`∑ |f b|²` over the orthonormal bases of the subspaces of `R` whose dimension is at most `dim E`.
This is the part of the Eckart-Young theorem that is needed at a critical point.
-/

@[expose] public section


open Module
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- There is an orthonormal basis of `E` with orthogonal images under `f`. -/
theorem exists_orthogonal_images (f : V →ₗ[ℝ] H) (E : Submodule ℝ V) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E, ∀ i j, i ≠ j → ⟪f (b i), f (b j)⟫ = 0 := by
  let g : E →ₗ[ℝ] H := f ∘ₗ E.subtype
  have hT : (LinearMap.adjoint g ∘ₗ g).IsSymmetric := fun x y => by
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  refine ⟨hT.eigenvectorBasis rfl, fun i j hij => ?_⟩
  have h1 : ⟪(LinearMap.adjoint g ∘ₗ g) (hT.eigenvectorBasis rfl i), hT.eigenvectorBasis rfl j⟫ =
      ⟪f (hT.eigenvectorBasis rfl i), f (hT.eigenvectorBasis rfl j)⟫ := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]; rfl
  rw [← h1, hT.apply_eigenvectorBasis, inner_smul_left, (hT.eigenvectorBasis rfl).orthonormal.2 hij,
    mul_zero]

theorem kyFan {f : V →ₗ[ℝ] H} {E R E' : Submodule ℝ V} (hER : E ≤ R) (hE'R : E' ≤ R)
    (hdim : finrank ℝ E' ≤ finrank ℝ E)
    (horth : ∀ e ∈ E, ∀ v ∈ R, v ∈ Eᗮ → ⟪f e, f v⟫ = 0)
    (hdom : ∀ e ∈ E, ∀ v ∈ R, v ∈ Eᗮ → ‖f v‖ * ‖e‖ ≤ ‖f e‖ * ‖v‖)
    (b' : OrthonormalBasis (Fin (finrank ℝ E')) ℝ E') :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E, ∑ j, ‖f (b' j)‖ ^ 2 ≤ ∑ i, ‖f (b i)‖ ^ 2 := by
  obtain ⟨b, hb⟩ := exists_orthogonal_images f E
  refine ⟨b, ?_⟩
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | hpos
  · have : finrank ℝ E' = 0 := by omega
    have h1 : IsEmpty (Fin (finrank ℝ E')) := by rw [this]; infer_instance
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, hpos⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => ‖f (b i)‖ ^ 2
  set c := ‖f (b i₀)‖ ^ 2 with hc
  have hc0 : 0 ≤ c := sq_nonneg _
  have hbn : ∀ i, ‖(b i : V)‖ = 1 := fun i => b.orthonormal.1 i
  -- the bound for one unit vector of `R`
  have h1 : ∀ u ∈ R, ‖u‖ = 1 →
      ‖f u‖ ^ 2 ≤ c + ∑ i, (‖f (b i)‖ ^ 2 - c) * ⟪(b i : V), u⟫ ^ 2 := by
    intro u hu hu1
    let e : V := ∑ i, ⟪(b i : V), u⟫ • (b i : V)
    have heE : e ∈ E := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2
    have hbv : ∀ i, ⟪(b i : V), u - e⟫ = 0 := by
      intro i
      rw [inner_sub_right, inner_sum]
      simp_rw [inner_smul_right]
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, hbn]; ring
      · intro j _ hj
        have : ⟪b i, b j⟫ = 0 := b.orthonormal.2 (Ne.symm hj)
        rw [Submodule.coe_inner] at this
        rw [this, mul_zero]
      · simp
    have hvE : u - e ∈ Eᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have h2 := b.sum_repr ⟨w, hw⟩
      have h3 : w = ∑ i, b.repr ⟨w, hw⟩ i • (b i : V) := by
        simpa using (congrArg Subtype.val h2).symm
      rw [h3, sum_inner]
      exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, hbv i, mul_zero]
    have hvR : u - e ∈ R := R.sub_mem hu (hER heE)
    have hsum : f u = f e + f (u - e) := by rw [← map_add]; congr 1; abel
    have h4 : ‖f u‖ ^ 2 = ‖f e‖ ^ 2 + ‖f (u - e)‖ ^ 2 := by
      rw [hsum, norm_add_sq_real, horth e heE _ hvR hvE]; ring
    have h5 : ‖f e‖ ^ 2 = ∑ i, ‖f (b i)‖ ^ 2 * ⟪(b i : V), u⟫ ^ 2 := by
      have : f e = ∑ i, ⟪(b i : V), u⟫ • f (b i : V) := by simp [e, map_sum]
      rw [← real_inner_self_eq_norm_sq, this, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
        simp only [conj_trivial]; ring
      · intro j _ hj
        rw [inner_smul_left, inner_smul_right, hb i j (Ne.symm hj), mul_zero, mul_zero]
      · simp
    have h6 : ‖e‖ ^ 2 = ∑ i, ⟪(b i : V), u⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [e]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hbn]
        simp only [conj_trivial]; ring
      · intro j _ hj
        have : ⟪b i, b j⟫ = 0 := b.orthonormal.2 (Ne.symm hj)
        rw [Submodule.coe_inner] at this
        rw [inner_smul_left, inner_smul_right, this, mul_zero, mul_zero]
      · simp
    have h7 : ‖u‖ ^ 2 = ‖e‖ ^ 2 + ‖u - e‖ ^ 2 := by
      have : ⟪e, u - e⟫ = 0 := (Submodule.mem_orthogonal _ _).1 hvE e heE
      conv_lhs => rw [show u = e + (u - e) by abel]
      rw [norm_add_sq_real, this]; ring
    have h8 : ‖f (u - e)‖ ^ 2 ≤ c * ‖u - e‖ ^ 2 := by
      have := hdom (b i₀) (b i₀).2 (u - e) hvR hvE
      rw [hbn, mul_one] at this
      calc ‖f (u - e)‖ ^ 2 ≤ (‖f (b i₀)‖ * ‖u - e‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = _ := by rw [mul_pow]
    rw [hu1] at h7
    have h9 : ∑ i, (‖f (b i)‖ ^ 2 - c) * ⟪(b i : V), u⟫ ^ 2 = ‖f e‖ ^ 2 - c * ‖e‖ ^ 2 := by
      rw [h5, h6, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h4, h9]
    have : c * ‖u - e‖ ^ 2 = c - c * ‖e‖ ^ 2 := by
      have : ‖u - e‖ ^ 2 = 1 - ‖e‖ ^ 2 := by linarith
      rw [this]; ring
    linarith
  -- summation
  have ho : Orthonormal ℝ fun j => (b' j : V) := by
    have := b'.orthonormal
    exact this.comp_linearIsometry E'.subtypeₗᵢ
  calc ∑ j, ‖f (b' j)‖ ^ 2
      ≤ ∑ j, (c + ∑ i, (‖f (b i)‖ ^ 2 - c) * ⟪(b i : V), (b' j : V)⟫ ^ 2) :=
        Finset.sum_le_sum fun j _ => h1 _ (hE'R (b' j).2) (b'.orthonormal.1 j)
    _ = finrank ℝ E' * c + ∑ i, (‖f (b i)‖ ^ 2 - c) * ∑ j, ⟪(b i : V), (b' j : V)⟫ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        simp [Finset.mul_sum]
    _ ≤ finrank ℝ E * c + ∑ i, (‖f (b i)‖ ^ 2 - c) * 1 := by
        refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hdim) hc0)
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hi₀ i)))
        have h2 := ho.sum_inner_products_le (b i : V) (s := Finset.univ)
        rw [hbn, one_pow] at h2
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h2
        rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
    _ = ∑ i, ‖f (b i)‖ ^ 2 := by
        simp [Finset.sum_sub_distrib]

end LinearFlow
