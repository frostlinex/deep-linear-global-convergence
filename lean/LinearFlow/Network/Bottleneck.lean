module

public import LinearFlow.Network.Limit
public import LinearFlow.Network.KyFan

/-!
# Critical points at a bottleneck

If one of the idempotents `p i`, `1 ≤ i ≤ N - 1`, vanishes at a critical point with positive
semidefinite second variation, then the point is a global minimizer. In the paper this is
Lemma 7.1(b), (c); there `p i = 0` means that the rank of the product equals the width `d i`.
-/

@[expose] public section


open Matrix WithLp Module
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

/-! ### Rows as Euclidean vectors -/

section rows
variable {q p : ℕ}

/-- The row `a` of `M` as a Euclidean vector. -/
def rowv (M : Matrix (Fin q) (Fin p) ℝ) (a : Fin q) : EuclideanSpace ℝ (Fin p) := toLp 2 (M a)

theorem inner_toLp (v w : Fin p → ℝ) : ⟪(toLp 2 v : EuclideanSpace ℝ (Fin p)), toLp 2 w⟫ = v ⬝ᵥ w := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

theorem norm_toLp_sq (v : Fin p → ℝ) : ‖(toLp 2 v : EuclideanSpace ℝ (Fin p))‖ ^ 2 = v ⬝ᵥ v := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp]

theorem ip_self_eq_rows (M : Matrix (Fin q) (Fin p) ℝ) : ip M M = ∑ a, ‖rowv M a‖ ^ 2 := by
  simp only [rowv, norm_toLp_sq]; rfl

/-- The linear map `v ↦ M v` on Euclidean spaces. -/
def eucl (M : Matrix (Fin q) (Fin p) ℝ) : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin q) where
  toFun v := toLp 2 (M *ᵥ ofLp v)
  map_add' v w := by ext i; simp [Matrix.mulVec_add]
  map_smul' r v := by ext i; simp [Matrix.mulVec_smul]

theorem eucl_apply (M : Matrix (Fin q) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    eucl M v = toLp 2 (M *ᵥ ofLp v) := rfl

theorem norm_eucl_sq (M : Matrix (Fin q) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖eucl M v‖ ^ 2 = ∑ a, ⟪v, rowv M a⟫ ^ 2 := by
  rw [eucl_apply, norm_toLp_sq]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : ⟪v, rowv M a⟫ = (M *ᵥ ofLp v) a := by
    rw [real_inner_comm]; exact inner_toLp (M a) (ofLp v)
  rw [this]; ring

/-- The distance from `y` to a point `t` of `E` in an orthonormal basis of `E`. -/
theorem norm_sub_sq_basis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {E : Submodule ℝ V} {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ E) {t : V} (ht : t ∈ E) (y : V) :
    ‖t - y‖ ^ 2 = ‖y‖ ^ 2 + ∑ j, (⟪(b j : V), t⟫ ^ 2 - 2 * ⟪(b j : V), t⟫ * ⟪(b j : V), y⟫) := by
  have h1 : t = ∑ j, ⟪(b j : V), t⟫ • (b j : V) := by
    have := congrArg Subtype.val (b.sum_repr ⟨t, ht⟩)
    simpa [OrthonormalBasis.repr_apply_apply] using this.symm
  have h2 : ⟪t, y⟫ = ∑ j, ⟪(b j : V), t⟫ * ⟪(b j : V), y⟫ := by
    conv_lhs => rw [h1]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_left]; rfl
  have h3 : ‖t‖ ^ 2 = ∑ j, ⟪(b j : V), t⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [h1]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_left, ← h1]; simp [sq]
  rw [norm_sub_sq_real, h2, h3, Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [mul_assoc]
  ring

end rows

variable {d : ℕ → ℕ} {p : ℕ} {X : Matrix (Fin (d 0)) (Fin p) ℝ} {A : Chain d}

/-- **Lemma 7.1(b), (c).** -/
theorem isMin_of_prj_eq_zero {L : ℕ} {Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ}
    {κ : Matrix (Fin p) (Fin (d (L + 1))) ℝ} {i : ℕ} (hi : 1 ≤ i) (hiL : i ≤ L)
    (h1 : (pre X A (L + 1) - Y) * (pre X A (L + 1))ᵀ = 0)
    (h2 : (suf (L + 1) A 0)ᵀ * (pre X A (L + 1) - Y) * Xᵀ = 0)
    (hpsd : ∀ M M', 0 ≤ sv X (L + 1) Y A 0 L M M') (hp : prj X (L + 1) A κ i = 0) (A' : Chain d) :
    ip (pre X A (L + 1) - Y) (pre X A (L + 1) - Y) ≤
      ip (pre X A' (L + 1) - Y) (pre X A' (L + 1) - Y) := by
  have hiN : i ≤ L + 1 := hiL.trans (Nat.le_succ L)
  have hGP : pre X A i * κ * suf (L + 1) A i = 1 := (sub_eq_zero.1 hp).symm
  have hT : suf (L + 1) A i * pre X A i = pre X A (L + 1) := suf_mul_pre hiN
  -- the two criticality equations for the factorization `T = P G`
  have h3 : (pre X A (L + 1) - Y) * (pre X A i)ᵀ = 0 := by
    have e1 : (pre X A (L + 1) - Y) * (pre X A i)ᵀ =
        (pre X A (L + 1) - Y) * (pre X A (L + 1))ᵀ * (κᵀ * (pre X A i)ᵀ) := by
      calc (pre X A (L + 1) - Y) * (pre X A i)ᵀ
          = (pre X A (L + 1) - Y) * (pre X A i)ᵀ * (pre X A i * κ * suf (L + 1) A i)ᵀ := by
            rw [hGP, Matrix.transpose_one, Matrix.mul_one]
        _ = (pre X A (L + 1) - Y) * (suf (L + 1) A i * pre X A i)ᵀ * (κᵀ * (pre X A i)ᵀ) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hT]
    rw [e1, h1, Matrix.zero_mul]
  have h4 : (suf (L + 1) A i)ᵀ * (pre X A (L + 1) - Y) * Xᵀ = 0 := by
    have e1 : (suf (L + 1) A i)ᵀ * (pre X A (L + 1) - Y) * Xᵀ =
        (X * κ * suf (L + 1) A i)ᵀ * ((suf (L + 1) A 0)ᵀ * (pre X A (L + 1) - Y) * Xᵀ) := by
      have e2 : suf (L + 1) A 0 = suf (L + 1) A i * seg A 0 i := (suf_mul_seg (Nat.zero_le i) hiN).symm
      have e3 : seg A 0 i * (X * κ * suf (L + 1) A i) = 1 := by
        rw [← hGP, pre]; simp only [Matrix.mul_assoc]
      calc (suf (L + 1) A i)ᵀ * (pre X A (L + 1) - Y) * Xᵀ
          = (seg A 0 i * (X * κ * suf (L + 1) A i))ᵀ * (suf (L + 1) A i)ᵀ *
              (pre X A (L + 1) - Y) * Xᵀ := by rw [e3, Matrix.transpose_one, Matrix.one_mul]
        _ = _ := by rw [e2]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e1, h2, Matrix.mul_zero]
  -- the curvature inequality
  have hcurv : ∀ (ζ : Fin (d i) → ℝ) (η : Fin (d 0) → ℝ), pre X A i *ᵥ (η ᵥ* X) = 0 →
      ((Y *ᵥ (η ᵥ* X)) ⬝ᵥ (Y *ᵥ (η ᵥ* X))) * ((ζ ᵥ* pre X A i) ⬝ᵥ (ζ ᵥ* pre X A i)) ≤
        ((Y *ᵥ (ζ ᵥ* pre X A i)) ⬝ᵥ (Y *ᵥ (ζ ᵥ* pre X A i))) * ((η ᵥ* X) ⬝ᵥ (η ᵥ* X)) := by
    intro ζ η hGv
    obtain ⟨e, he⟩ : ∃ e, e = ζ ᵥ* pre X A i := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = η ᵥ* X := ⟨_, rfl⟩
    rw [← he, ← hv]
    rw [← hv] at hGv
    obtain ⟨b, hb⟩ : ∃ b, b = Y *ᵥ v := ⟨_, rfl⟩
    have hev : e ⬝ᵥ v = 0 := by rw [he, ← dotProduct_mulVec, hGv, dotProduct_zero]
    have hTv : pre X A (L + 1) *ᵥ v = 0 := by rw [← hT, ← mulVec_mulVec, hGv, mulVec_zero]
    have hTe : pre X A (L + 1) *ᵥ e = Y *ᵥ e := by
      rw [← sub_eq_zero, ← Matrix.sub_mulVec, he, ← mulVec_transpose, mulVec_mulVec, h3, zero_mulVec]
    have heκ : e ᵥ* κ ᵥ* pre X A (L + 1) = e := by
      rw [he, vecMul_vecMul, vecMul_vecMul, ← hT]
      have : pre X A i * (κ * (suf (L + 1) A i * pre X A i)) = pre X A i := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGP, Matrix.one_mul]
      rw [this]
    have hs := hpsd (vecMulVec b (e ᵥ* κ) * A L) (A 0 * vecMulVec (X *ᵥ e) η)
    have e1 : var1 X (L + 1) A 0 L (vecMulVec b (e ᵥ* κ) * A L) (A 0 * vecMulVec (X *ᵥ e) η) =
        vecMulVec b e + vecMulVec (Y *ᵥ e) v := by
      have e2 : suf (L + 1) A (L + 1) * (vecMulVec b (e ᵥ* κ) * A L) * pre X A L = vecMulVec b e := by
        rw [suf_self, Matrix.one_mul, Matrix.mul_assoc, ← pre_succ, vecMulVec_mul, heκ]
      have e3 : suf (L + 1) A (0 + 1) * (A 0 * vecMulVec (X *ᵥ e) η) * pre X A 0 =
          vecMulVec (Y *ᵥ e) v := by
        rw [← Matrix.mul_assoc, ← suf_first (Nat.succ_pos L), pre_zero, mul_vecMulVec_mul, ← hv,
          mulVec_mulVec, ← hTe]
        rfl
      rw [var1, e2, e3]
    have e4 : var2 X (L + 1) A 0 L (vecMulVec b (e ᵥ* κ) * A L) (A 0 * vecMulVec (X *ᵥ e) η) =
        (e ⬝ᵥ e) • vecMulVec b v := by
      have e5 : A L * (seg A (0 + 1) L * A 0) = suf (L + 1) A 0 := by
        rw [← Matrix.mul_assoc, ← seg_succ A (hi.trans hiL), suf_first (Nat.succ_pos L)]; rfl
      calc var2 X (L + 1) A 0 L (vecMulVec b (e ᵥ* κ) * A L) (A 0 * vecMulVec (X *ᵥ e) η)
          = vecMulVec b (e ᵥ* κ) * (A L * (seg A (0 + 1) L * A 0)) * vecMulVec (X *ᵥ e) η * X := by
            rw [var2, suf_self, Matrix.one_mul, pre_zero]; simp only [Matrix.mul_assoc]
        _ = vecMulVec b (e ᵥ* κ) * (suf (L + 1) A 0 * vecMulVec (X *ᵥ e) η * X) := by
            rw [e5]; simp only [Matrix.mul_assoc]
        _ = vecMulVec b (e ᵥ* κ) * vecMulVec (pre X A (L + 1) *ᵥ e) v := by
            rw [mul_vecMulVec_mul, ← hv, mulVec_mulVec]; rfl
        _ = _ := by
            rw [vecMulVec_mul_vecMulVec, dotProduct_mulVec, heκ, vecMulVec_smul]
    rw [sv, e1, e4, ip_smul_right, ip_add_left, ip_add_right, ip_add_right, ip_vecMulVec_vecMulVec,
      ip_vecMulVec_vecMulVec, ip_vecMulVec_vecMulVec, ip_vecMulVec_vecMulVec, hev, dotProduct_comm v e,
      hev, ip_comm (pre X A (L + 1) - Y), ip_vecMulVec, Matrix.sub_mulVec, hTv, zero_sub, ← hb,
      dotProduct_neg] at hs
    rw [← hb]
    linarith
  -- translation to Euclidean spaces
  let E := LinearMap.range (eucl (pre X A i)ᵀ)
  let R := LinearMap.range (eucl Xᵀ)
  let E' := LinearMap.range (eucl (pre X A' i)ᵀ)
  have hsub : ∀ B : Chain d, LinearMap.range (eucl (pre X B i)ᵀ) ≤ R := by
    rintro B _ ⟨ζ, rfl⟩
    refine ⟨toLp 2 ((seg B 0 i)ᵀ *ᵥ ofLp ζ), ?_⟩
    rw [eucl_apply, eucl_apply, ofLp_toLp, mulVec_mulVec, pre, Matrix.transpose_mul]
  have hdimE : finrank ℝ E = d i := by
    have hinj : Function.Injective (eucl (pre X A i)ᵀ) := by
      rw [injective_iff_map_eq_zero]
      intro ζ hζ
      have e1 : ofLp ζ ᵥ* pre X A i = 0 := by
        have := congrArg ofLp hζ
        rwa [eucl_apply, ofLp_toLp, mulVec_transpose] at this
      have e2 : ofLp ζ = 0 := by
        calc ofLp ζ = ofLp ζ ᵥ* (pre X A i * κ * suf (L + 1) A i) := by rw [hGP, vecMul_one]
          _ = ofLp ζ ᵥ* pre X A i ᵥ* (κ * suf (L + 1) A i) := by
              rw [vecMul_vecMul, Matrix.mul_assoc]
          _ = 0 := by rw [e1, zero_vecMul]
      ext j; exact congrFun e2 j
    have := LinearMap.finrank_range_of_inj hinj
    rwa [finrank_euclideanSpace_fin] at this
  have hdimE' : finrank ℝ E' ≤ finrank ℝ E := by
    rw [hdimE]
    have := LinearMap.finrank_range_le (eucl (pre X A' i)ᵀ)
    rwa [finrank_euclideanSpace_fin] at this
  have hperp : ∀ v ∈ Eᗮ, pre X A i *ᵥ ofLp v = 0 := by
    intro v hv
    ext j
    have e1 := (Submodule.mem_orthogonal _ _).1 hv (eucl (pre X A i)ᵀ (toLp 2 (Pi.single j 1))) ⟨_, rfl⟩
    have e2 : ⟪eucl (pre X A i)ᵀ (toLp 2 (Pi.single j 1)), v⟫ = (pre X A i *ᵥ ofLp v) j := by
      have := inner_toLp ((pre X A i)ᵀ *ᵥ Pi.single j 1) (ofLp v)
      rw [mulVec_transpose, ← dotProduct_mulVec, single_one_dotProduct] at this
      rw [← this, eucl_apply, ofLp_toLp, mulVec_transpose]
    rw [← e2, e1]; rfl
  have hrange : ∀ {q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) (ζ : EuclideanSpace ℝ (Fin q)),
      ofLp (eucl Mᵀ ζ) = ofLp ζ ᵥ* M := fun M ζ => by
    rw [eucl_apply, ofLp_toLp, mulVec_transpose]
  obtain ⟨b, hb⟩ := kyFan (f := eucl Y) (E := E) (R := R) (E' := E') (hsub A) (hsub A') hdimE'
    (by
      rintro _ ⟨ζ, rfl⟩ _ ⟨η, rfl⟩ hv
      have hGv := hperp _ hv
      rw [hrange] at hGv
      rw [eucl_apply Y, eucl_apply Y, inner_toLp, hrange, hrange]
      have e1 : Y *ᵥ (ofLp ζ ᵥ* pre X A i) = pre X A (L + 1) *ᵥ (ofLp ζ ᵥ* pre X A i) := by
        symm
        rw [← sub_eq_zero, ← Matrix.sub_mulVec, ← mulVec_transpose, mulVec_mulVec, h3, zero_mulVec]
      have e2 : ((suf (L + 1) A i)ᵀ * Y) *ᵥ (ofLp η ᵥ* X) = 0 := by
        have e3 : ((suf (L + 1) A i)ᵀ * (pre X A (L + 1) - Y)) *ᵥ (ofLp η ᵥ* X) = 0 := by
          rw [← mulVec_transpose, mulVec_mulVec, h4, zero_mulVec]
        have e4 : ((suf (L + 1) A i)ᵀ * pre X A (L + 1)) *ᵥ (ofLp η ᵥ* X) = 0 := by
          rw [← hT, ← mulVec_mulVec, ← mulVec_mulVec, hGv, mulVec_zero, mulVec_zero]
        rw [Matrix.mul_sub, Matrix.sub_mulVec, e4, zero_sub, neg_eq_zero] at e3
        exact e3
      rw [e1, ← hT, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
        mulVec_mulVec, e2, zero_dotProduct])
    (by
      rintro _ ⟨ζ, rfl⟩ _ ⟨η, rfl⟩ hv
      have hGv := hperp _ hv
      rw [hrange] at hGv
      have e1 := hcurv (ofLp ζ) (ofLp η) hGv
      rw [← norm_toLp_sq, ← norm_toLp_sq, ← norm_toLp_sq, ← norm_toLp_sq, ← mul_pow, ← mul_pow] at e1
      have e2 := abs_le_of_sq_le_sq' e1 (by positivity)
      have e3 : ∀ {q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) (ζ : EuclideanSpace ℝ (Fin q)),
          eucl Mᵀ ζ = toLp 2 (ofLp ζ ᵥ* M) := fun M ζ => by rw [eucl_apply, mulVec_transpose]
      rw [eucl_apply Y, eucl_apply Y, e3, e3]
      exact e2.2)
    (stdOrthonormalBasis ℝ E')
  -- the two sums of squares
  have hrow : ∀ (B : Chain d) (a : Fin (d (L + 1))),
      rowv (pre X B (L + 1)) a ∈ LinearMap.range (eucl (pre X B i)ᵀ) := by
    intro B a
    refine ⟨toLp 2 (suf (L + 1) B i a), ?_⟩
    rw [eucl_apply, ofLp_toLp, mulVec_transpose, rowv, ← suf_mul_pre hiN]
    rfl
  have hsubrow : ∀ (M M' : Matrix (Fin (d (L + 1))) (Fin p) ℝ) a, rowv (M - M') a = rowv M a - rowv M' a :=
    fun M M' a => rfl
  have hlow : ∑ a, ‖rowv Y a‖ ^ 2 - ∑ j, ‖eucl Y (stdOrthonormalBasis ℝ E' j)‖ ^ 2 ≤
      ip (pre X A' (L + 1) - Y) (pre X A' (L + 1) - Y) := by
    rw [ip_self_eq_rows]
    simp_rw [norm_eucl_sq]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hsubrow, norm_sub_sq_basis (stdOrthonormalBasis ℝ E') (hrow A' a), sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    nlinarith [sq_nonneg (⟪(stdOrthonormalBasis ℝ E' j : EuclideanSpace ℝ (Fin p)), rowv (pre X A' (L + 1)) a⟫ -
      ⟪(stdOrthonormalBasis ℝ E' j : EuclideanSpace ℝ (Fin p)), rowv Y a⟫)]
  have hval : ip (pre X A (L + 1) - Y) (pre X A (L + 1) - Y) =
      ∑ a, ‖rowv Y a‖ ^ 2 - ∑ j, ‖eucl Y (b j)‖ ^ 2 := by
    rw [ip_self_eq_rows]
    simp_rw [norm_eucl_sq]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsubrow, norm_sub_sq_basis b (hrow A a), sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : ⟪(b j : EuclideanSpace ℝ (Fin p)), rowv (pre X A (L + 1)) a⟫ =
        ⟪(b j : EuclideanSpace ℝ (Fin p)), rowv Y a⟫ := by
      obtain ⟨ζ, hζ⟩ := (b j).2
      rw [← sub_eq_zero, ← inner_sub_right, ← hsubrow, ← hζ]
      show ⟪toLp 2 ((pre X A i)ᵀ *ᵥ ofLp ζ), toLp 2 ((pre X A (L + 1) - Y) a)⟫ = 0
      rw [inner_toLp, dotProduct_comm]
      have : ((pre X A (L + 1) - Y) *ᵥ ((pre X A i)ᵀ *ᵥ ofLp ζ)) a = 0 := by
        rw [mulVec_mulVec, h3, zero_mulVec]; rfl
      exact this
    rw [e1]; ring
  rw [hval]
  linarith

end LinearFlow
