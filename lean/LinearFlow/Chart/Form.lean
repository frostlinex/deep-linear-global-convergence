module

public import LinearFlow.Chart.Rotation
public import LinearFlow.Chart.Cholesky

/-!
# The quadratic part of the loss

In the bases of (7.4) the loss is `½ B(D, D) + ½ |Q - M_⊥|²`, where `D` collects the blocks
`Π₁₁ - S`, `Π₁₂`, `Π₂₁` and `B` is a symmetric bilinear form whose coefficients are analytic functions of
the parameters. This is (8.4). At the critical point `B` is the form (8.5), and it is positive definite
on the slice `Π₂₁ + Π₁₂ᵀ = 0` (for the tied pairs).
-/

@[expose] public section


open Matrix Set Filter Topology

noncomputable section
namespace LinearFlow

variable {r bo bi : ℕ} {σ : Fin r → ℝ} {s : ℕ → ℝ}

/-- Matrices in the bases of (7.4). -/
abbrev BM (r bo bi : ℕ) : Type := Matrix (Fin r ⊕ Fin bo) (Fin r ⊕ Fin bi) ℝ

/-- The slice: the lower right block vanishes, and so does the symmetric combination of the
off-diagonal entries that belong to a tie. -/
def slice (bo bi : ℕ) (σ : Fin r → ℝ) (s : ℕ → ℝ) : Submodule ℝ (BM r bo bi) where
  carrier := {D | (∀ i j, D (Sum.inr i) (Sum.inr j) = 0) ∧
    ∀ (i : Fin r) (j : ℕ) (h : Tie bo bi σ s i j),
      D (Sum.inr ⟨j, h.2.1⟩) (Sum.inl i) + D (Sum.inl i) (Sum.inr ⟨j, h.1⟩) = 0}
  add_mem' := by
    rintro D D' ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun i j => by rw [Matrix.add_apply, h1, h3, add_zero], fun i j h => ?_⟩
    have e1 := h2 i j h
    have e2 := h4 i j h
    rw [Matrix.add_apply, Matrix.add_apply]; linarith
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => add_zero _⟩
  smul_mem' := by
    rintro c D ⟨h1, h2⟩
    refine ⟨fun i j => by rw [Matrix.smul_apply, h1, smul_zero], fun i j h => ?_⟩
    rw [Matrix.smul_apply, Matrix.smul_apply, ← smul_add, h2 i j h, smul_zero]

theorem toBlocks₂₂_of_mem {D : BM r bo bi} (hD : D ∈ slice bo bi σ s) : D.toBlocks₂₂ = 0 := by
  ext i j; exact hD.1 i j

/-- The bilinear form. The parameters are `R = Π₁₁⁻¹`, `E = Q - M_⊥` and `B₀ = Π₁₂`. -/
def bf (R : Matrix (Fin r) (Fin r) ℝ) (E : Matrix (Fin bo) (Fin bi) ℝ) (B₀ : Matrix (Fin r) (Fin bi) ℝ)
    (D D' : BM r bo bi) : ℝ :=
  ip D D' + ip (D.toBlocks₂₁ * R * D'.toBlocks₁₂) E + ip (D'.toBlocks₂₁ * R * D.toBlocks₁₂) E +
    ip (D.toBlocks₂₁ * R * B₀) (D'.toBlocks₂₁ * R * B₀)

theorem toBlocks_add (D D' : BM r bo bi) : (D + D').toBlocks₁₂ = D.toBlocks₁₂ + D'.toBlocks₁₂ ∧
    (D + D').toBlocks₂₁ = D.toBlocks₂₁ + D'.toBlocks₂₁ := ⟨rfl, rfl⟩

theorem toBlocks_smul (c : ℝ) (D : BM r bo bi) : (c • D).toBlocks₁₂ = c • D.toBlocks₁₂ ∧
    (c • D).toBlocks₂₁ = c • D.toBlocks₂₁ := ⟨rfl, rfl⟩

/-- The form as a bilinear map. -/
def bfL (R : Matrix (Fin r) (Fin r) ℝ) (E : Matrix (Fin bo) (Fin bi) ℝ) (B₀ : Matrix (Fin r) (Fin bi) ℝ) :
    BM r bo bi →ₗ[ℝ] BM r bo bi →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (bf R E B₀)
    (fun D D' D'' => by
      simp only [bf, (toBlocks_add _ _).1, (toBlocks_add _ _).2, Matrix.add_mul, Matrix.mul_add, ip_add_left]
      ring)
    (fun c D D' => by
      simp only [bf, (toBlocks_smul _ _).1, (toBlocks_smul _ _).2, Matrix.smul_mul, Matrix.mul_smul, ip_smul_left,
        smul_eq_mul]
      ring)
    (fun D D' D'' => by
      simp only [bf, (toBlocks_add _ _).1, (toBlocks_add _ _).2, Matrix.add_mul, Matrix.mul_add, ip_add_left, ip_add_right]
      ring)
    (fun c D D' => by
      simp only [bf, (toBlocks_smul _ _).1, (toBlocks_smul _ _).2, Matrix.smul_mul, Matrix.mul_smul, ip_smul_left,
        ip_smul_right, smul_eq_mul]
      ring)

theorem bf_symm (R : Matrix (Fin r) (Fin r) ℝ) (E : Matrix (Fin bo) (Fin bi) ℝ) (B₀ : Matrix (Fin r) (Fin bi) ℝ)
    (D D' : BM r bo bi) : bf R E B₀ D D' = bf R E B₀ D' D := by
  simp only [bf]
  rw [ip_comm D D', ip_comm (D.toBlocks₂₁ * R * B₀)]; ring

/-- The form in a system of vectors. -/
theorem qf_bf {m : ℕ} (R : Matrix (Fin r) (Fin r) ℝ) (E : Matrix (Fin bo) (Fin bi) ℝ)
    (B₀ : Matrix (Fin r) (Fin bi) ℝ) (β : Fin m → BM r bo bi) (y : Fin m → ℝ) :
    qf (Matrix.of fun a b => bf R E B₀ (β a) (β b)) y = bf R E B₀ (∑ a, y a • β a) (∑ a, y a • β a) := by
  show _ = bfL R E B₀ (∑ a, y a • β a) (∑ a, y a • β a)
  rw [map_sum (bfL R E B₀) (fun a => y a • β a) Finset.univ, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply]
  show y a * bf R E B₀ (β a) (β b) * y b = y b • (y a • bf R E B₀ (β a) (β b))
  simp only [smul_eq_mul]; ring

/-- **(8.4)** The loss in the bases of (7.4). -/
theorem loss_blocks (T : BM r bo bi) (D : BM r bo bi) (Q : Matrix (Fin bo) (Fin bi) ℝ)
    (h11 : T.toBlocks₁₁ = Matrix.diagonal σ + D.toBlocks₁₁) (h12 : T.toBlocks₁₂ = D.toBlocks₁₂)
    (h21 : T.toBlocks₂₁ = D.toBlocks₂₁) (h22 : D.toBlocks₂₂ = 0)
    (hQ : T.toBlocks₂₂ = T.toBlocks₂₁ * T.toBlocks₁₁⁻¹ * T.toBlocks₁₂ + Q) :
    ip (T - blk bo bi σ s) (T - blk bo bi σ s) =
      bf T.toBlocks₁₁⁻¹ (Q - rdiag bo bi s) T.toBlocks₁₂ D D + ip (Q - rdiag bo bi s) (Q - rdiag bo bi s) := by
  have e11 : (T - blk bo bi σ s).toBlocks₁₁ = D.toBlocks₁₁ := by
    show T.toBlocks₁₁ - Matrix.diagonal σ = _
    rw [h11]; abel
  have e12 : (T - blk bo bi σ s).toBlocks₁₂ = D.toBlocks₁₂ := by
    show T.toBlocks₁₂ - 0 = _
    rw [h12, sub_zero]
  have e21 : (T - blk bo bi σ s).toBlocks₂₁ = D.toBlocks₂₁ := by
    show T.toBlocks₂₁ - 0 = _
    rw [h21, sub_zero]
  have e22 : (T - blk bo bi σ s).toBlocks₂₂ =
      D.toBlocks₂₁ * T.toBlocks₁₁⁻¹ * D.toBlocks₁₂ + (Q - rdiag bo bi s) := by
    show T.toBlocks₂₂ - rdiag bo bi s = _
    rw [hQ, h12, h21]; abel
  rw [ip_blocks, e11, e12, e21, e22, bf, ip_blocks D D, h22, h12]
  simp only [ip_add_left, ip_add_right, ip_zero_left]
  rw [ip_comm (Q - rdiag bo bi s) (D.toBlocks₂₁ * T.toBlocks₁₁⁻¹ * D.toBlocks₁₂)]
  ring

/-- **(8.5)** At the critical point the form is positive definite on the slice. -/
theorem bf_pos (hσ : ∀ i, 0 < σ i) (hs : ∀ j, 0 ≤ s j) (hsσ : ∀ i j, j < bi → j < bo → s j ≤ σ i)
    {D : BM r bo bi} (hD : D ∈ slice bo bi σ s) (hne : D ≠ 0) :
    0 < bf (Matrix.diagonal σ)⁻¹ (0 - rdiag bo bi s) 0 D D := by
  let b : Fin r → Fin bi → ℝ := fun i j => D (Sum.inl i) (Sum.inr j)
  let c : Fin bo → Fin r → ℝ := fun l i => D (Sum.inr l) (Sum.inl i)
  let ct : Fin r → ℕ → ℝ := fun i j => if h : j < bo then c ⟨j, h⟩ i else 0
  let ρ : Fin r → ℕ → ℝ := fun i j => s j / σ i
  -- the cross term
  have hinv : (Matrix.diagonal σ)⁻¹ = Matrix.diagonal fun i => (σ i)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hσ i).ne'
  have hcross : ip (D.toBlocks₂₁ * (Matrix.diagonal σ)⁻¹ * D.toBlocks₁₂) (0 - rdiag bo bi s) =
      -∑ i, ∑ j : Fin bi, ρ i j * ct i j * b i j := by
    have e1 : ip (D.toBlocks₂₁ * (Matrix.diagonal σ)⁻¹ * D.toBlocks₁₂) (0 - rdiag bo bi s) =
        ∑ l : Fin bo, ∑ j : Fin bi, (∑ i, c l i * (σ i)⁻¹ * b i j) * (-(if l.val = j.val then s j.val else 0)) := by
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hinv, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.sub_apply, Matrix.zero_apply, zero_sub]
      rfl
    rw [e1, Finset.sum_comm, ← Finset.sum_neg_distrib]
    have e2 : ∀ j : Fin bi, ∑ l : Fin bo, (∑ i, c l i * (σ i)⁻¹ * b i j) * (-(if l.val = j.val then s j.val else 0)) =
        -∑ i, ρ i j * ct i j * b i j := by
      intro j
      by_cases hj : j.val < bo
      · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
        · rw [ite_eq_left rfl, mul_neg, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [ct, ρ, dite_eq_left hj]; ring
        · intro l _ hl
          have : l.val ≠ j.val := fun h => hl (Fin.ext h)
          simp [this]
        · simp
      · rw [Finset.sum_eq_zero, eq_comm, neg_eq_zero]
        · refine Finset.sum_eq_zero fun i _ => ?_
          simp only [ct, dite_eq_right hj, mul_zero, zero_mul]
        · intro l _
          have : l.val ≠ j.val := fun h => hj (h ▸ l.2)
          simp [this]
    rw [Finset.sum_congr rfl fun j _ => e2 j, Finset.sum_neg_distrib, Finset.sum_neg_distrib, Finset.sum_comm]
  -- the squares
  have hbb : ip D.toBlocks₁₂ D.toBlocks₁₂ = ∑ i, ∑ j : Fin bi, b i j ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq _).symm
  have hcc : ip D.toBlocks₂₁ D.toBlocks₂₁ = ∑ i, ∑ l : Fin bo, c l i ^ 2 := by
    have : ip D.toBlocks₂₁ D.toBlocks₂₁ = ∑ l : Fin bo, ∑ i, c l i * c l i := rfl
    rw [this, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => (sq _).symm
  have hct : ∀ i, ∑ j : Fin bi, ct i j ^ 2 ≤ ∑ l : Fin bo, c l i ^ 2 := by
    intro i
    have e1 : ∑ l : Fin bo, c l i ^ 2 = ∑ j ∈ Finset.range bo, ct i j ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => ct i j ^ 2) bo]
      exact Finset.sum_congr rfl fun l _ => by simp only [ct, dite_eq_left l.2]
    rw [e1, Fin.sum_univ_eq_sum_range (fun j => ct i j ^ 2) bi,
      ← Finset.sum_filter_of_ne (p := fun j => j < bo) (s := Finset.range bi)]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => sq_nonneg _
      exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
    · intro j _ hne'
      by_contra hj
      exact hne' (by simp only [ct, dite_eq_right hj]; norm_num)
  have hform : bf (Matrix.diagonal σ)⁻¹ (0 - rdiag bo bi s) 0 D D = ip D.toBlocks₁₁ D.toBlocks₁₁ +
      ∑ i, ((∑ l : Fin bo, c l i ^ 2 - ∑ j : Fin bi, ct i j ^ 2) +
        ∑ j : Fin bi, ((b i j - ρ i j * ct i j) ^ 2 + (1 - ρ i j ^ 2) * ct i j ^ 2)) := by
    rw [bf, ip_blocks D D, toBlocks₂₂_of_mem hD, hcross, hbb, hcc]
    simp only [Matrix.mul_zero, ip_zero_left, add_zero]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e : ∑ i, ∑ j : Fin bi, ((b i j - ρ i j * ct i j) ^ 2 + (1 - ρ i j ^ 2) * ct i j ^ 2) =
        ∑ i, ∑ j : Fin bi, b i j ^ 2 - 2 * ∑ i, ∑ j : Fin bi, ρ i j * ct i j * b i j +
          ∑ i, ∑ j : Fin bi, ct i j ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]; ring
  have hρ : ∀ i (j : Fin bi), ct i j ≠ 0 → 0 ≤ ρ i j ∧ ρ i j ≤ 1 := by
    intro i j h0
    have hj : j.val < bo := by
      by_contra hj; exact h0 (by simp only [ct, dite_eq_right hj])
    exact ⟨div_nonneg (hs _) (hσ i).le, (div_le_one (hσ i)).2 (hsσ i j j.2 hj)⟩
  have hterm : ∀ i (j : Fin bi), 0 ≤ (b i j - ρ i j * ct i j) ^ 2 + (1 - ρ i j ^ 2) * ct i j ^ 2 := by
    intro i j
    by_cases h0 : ct i j = 0
    · have e1 := sq_nonneg (b i j - ρ i j * ct i j)
      have e2 : (1 - ρ i j ^ 2) * ct i j ^ 2 = 0 := by rw [h0]; ring
      linarith
    · obtain ⟨h1, h2⟩ := hρ i j h0
      have : 0 ≤ 1 - ρ i j ^ 2 := by nlinarith
      positivity
  have hrow : ∀ i, 0 ≤ (∑ l : Fin bo, c l i ^ 2 - ∑ j : Fin bi, ct i j ^ 2) +
      ∑ j : Fin bi, ((b i j - ρ i j * ct i j) ^ 2 + (1 - ρ i j ^ 2) * ct i j ^ 2) := fun i =>
    add_nonneg (sub_nonneg.2 (hct i)) (Finset.sum_nonneg fun j _ => hterm i j)
  have hnn : 0 ≤ bf (Matrix.diagonal σ)⁻¹ (0 - rdiag bo bi s) 0 D D := by
    rw [hform]; exact add_nonneg (ip_self_nonneg _) (Finset.sum_nonneg fun i _ => hrow i)
  refine lt_of_le_of_ne hnn fun h0 => hne ?_
  rw [hform] at h0
  have h1 : ip D.toBlocks₁₁ D.toBlocks₁₁ = 0 := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hrow i
    have := ip_self_nonneg D.toBlocks₁₁
    linarith
  have h2 : ∀ i, (∑ l : Fin bo, c l i ^ 2 - ∑ j : Fin bi, ct i j ^ 2) +
      ∑ j : Fin bi, ((b i j - ρ i j * ct i j) ^ 2 + (1 - ρ i j ^ 2) * ct i j ^ 2) = 0 := fun i => by
    rw [h1, zero_add] at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hrow i).1 h0.symm i (Finset.mem_univ i)
  have h3 : ∀ i (j : Fin bi), (b i j - ρ i j * ct i j) ^ 2 + (1 - ρ i j ^ 2) * ct i j ^ 2 = 0 := fun i j => by
    have e1 := sub_nonneg.2 (hct i)
    have e2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hterm i j
    have e3 : ∑ j : Fin bi, ((b i j - ρ i j * ct i j) ^ 2 + (1 - ρ i j ^ 2) * ct i j ^ 2) = 0 := by linarith [h2 i]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm i j).1 e3 j (Finset.mem_univ j)
  have h4 : ∀ i (j : Fin bi), ct i j = 0 ∧ b i j = 0 := by
    intro i j
    have e0 := h3 i j
    by_cases hc : ct i j = 0
    · refine ⟨hc, ?_⟩
      rw [hc] at e0; simpa using e0
    · exfalso
      obtain ⟨e1, e2⟩ := hρ i j hc
      have e3 : 0 ≤ (1 - ρ i j ^ 2) * ct i j ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
      have e4 : (1 - ρ i j ^ 2) * ct i j ^ 2 = 0 := by nlinarith [sq_nonneg (b i j - ρ i j * ct i j)]
      have e5 : ρ i j ^ 2 = 1 := by
        rcases mul_eq_zero.1 e4 with h | h
        · linarith
        · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hc
      have e6 : ρ i j = 1 := by nlinarith
      have hj : j.val < bo := by
        by_contra hj; exact hc (by simp only [ct, dite_eq_right hj])
      have ht : Tie bo bi σ s i j := ⟨j.2, hj, by
        have := (div_eq_one_iff_eq (hσ i).ne').1 e6; exact this⟩
      have e7 := hD.2 i j ht
      have e8 : ct i j = D (Sum.inr ⟨j, hj⟩) (Sum.inl i) := by simp only [ct, dite_eq_left hj, c]
      have e9 : b i j = D (Sum.inl i) (Sum.inr j) := rfl
      have e10 : b i j - ρ i j * ct i j = 0 := by
        have : (b i j - ρ i j * ct i j) ^ 2 = 0 := by linarith
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      rw [e6, one_mul] at e10
      have e11 : ct i j + b i j = 0 := by rw [e8, e9]; exact e7
      exact hc (by linarith)
  have h5 : ∀ i l, c l i = 0 := by
    intro i l
    have e1 : ∑ j : Fin bi, ct i j ^ 2 = 0 := Finset.sum_eq_zero fun j _ => by rw [(h4 i j).1]; norm_num
    have e2 : ∑ j : Fin bi, ((b i j - ρ i j * ct i j) ^ 2 + (1 - ρ i j ^ 2) * ct i j ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ => h3 i j
    have e3 := h2 i
    rw [e1, e2, sub_zero, add_zero] at e3
    have e4 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg (c l i)).1 e3 l (Finset.mem_univ l)
    exact pow_eq_zero_iff two_ne_zero |>.1 e4
  have h6 := ip_self_eq_zero h1
  ext (i | i) (j | j)
  · exact congrFun (congrFun h6 i) j
  · exact (h4 i j).2
  · exact h5 j i
  · exact hD.1 i j

end LinearFlow
