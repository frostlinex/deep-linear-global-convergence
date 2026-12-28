module

public import LinearFlow.Chart.Form
public import LinearFlow.Spectral.Weyl

/-!
# The normal form (7.4)

If `(T - M) Tᵀ = 0` and `Tᵀ (T - M) = 0`, there are orthonormal bases in which `T` is `diag(S, 0)` and `M` is
`diag(S, M_⊥)` with positive diagonal `S` and a rectangular diagonal matrix `M_⊥`. This is Lemma 7.1(a).
-/

@[expose] public section


open Matrix Set WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {p q : ℕ}

/-- The linear map of a matrix between Euclidean spaces. -/
def mlin (A : Matrix (Fin q) (Fin p) ℝ) : Point p →L[ℝ] Point q :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

theorem mlin_apply (A : Matrix (Fin q) (Fin p) ℝ) (v : Point p) : mlin A v = toLp 2 (A *ᵥ v.ofLp) := rfl

theorem mlin_mul {k : ℕ} (A : Matrix (Fin k) (Fin q) ℝ) (B : Matrix (Fin q) (Fin p) ℝ) (v : Point p) :
    mlin (A * B) v = mlin A (mlin B v) := by
  rw [mlin_apply, mlin_apply, mlin_apply]; simp [Matrix.mulVec_mulVec]

theorem mlin_inner (A : Matrix (Fin q) (Fin p) ℝ) (v : Point p) (w : Point q) :
    ⟪mlin A v, w⟫ = ⟪v, mlin Aᵀ w⟫ := by
  rw [mlin_apply, mlin_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- A decreasing predicate on `Fin p` describes an initial segment. -/
theorem exists_initial {P : Fin p → Prop} (hP : ∀ a a', a ≤ a' → P a' → P a) :
    ∃ r ≤ p, ∀ a : Fin p, P a ↔ a.val < r := by
  classical
  by_cases h : ∃ n, ∃ h : n < p, ¬ P ⟨n, h⟩
  · obtain ⟨hr, hr'⟩ := Nat.find_spec h
    refine ⟨Nat.find h, hr.le, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
    · by_contra hlt
      exact hr' (hP _ a (Fin.mk_le_of_le_val (not_lt.1 hlt)) ha)
    · by_contra hn
      exact Nat.find_min h ha ⟨a.2, hn⟩
  · push Not at h
    exact ⟨p, le_rfl, fun a => ⟨fun _ => a.2, fun _ => h a.val a.2⟩⟩

/-- An orthonormal basis of eigenvectors of `Mᵀ M`, adapted to the kernel of `T`: the first `r` vectors span the
orthogonal complement of the kernel. -/
theorem exists_adapted_frame {T M : Matrix (Fin q) (Fin p) ℝ} (h1 : (T - M) * Tᵀ = 0) (h2 : Tᵀ * (T - M) = 0) :
    ∃ (r : ℕ) (v : Fin p → Point p) (h : Fin p → ℝ), r ≤ p ∧ Orthonormal ℝ v ∧
      (∀ a, a.val < r → mlin T (v a) ≠ 0 ∧ mlin M (v a) = mlin T (v a)) ∧ (∀ a, r ≤ a.val → mlin T (v a) = 0) ∧
      (∀ a, mlin Mᵀ (mlin M (v a)) = h a • v a) ∧ ∀ a a', r ≤ a.val → a ≤ a' → h a' ≤ h a := by
  -- identities between `T` and `M`
  have e1 : M * Tᵀ = T * Tᵀ := by rw [Matrix.sub_mul, sub_eq_zero] at h1; exact h1.symm
  have e2 : Tᵀ * M = Tᵀ * T := by rw [Matrix.mul_sub, sub_eq_zero] at h2; exact h2.symm
  have e3 : T * Mᵀ = T * Tᵀ := by
    have := congrArg Matrix.transpose e1
    simpa [Matrix.transpose_mul] using this
  have e4 : Mᵀ * T = Tᵀ * T := by
    have := congrArg Matrix.transpose e2
    simpa [Matrix.transpose_mul] using this
  let K : Submodule ℝ (Point p) := LinearMap.ker (mlin T : Point p →ₗ[ℝ] Point q)
  let H : Point p →L[ℝ] Point p := mlin (Mᵀ * M)
  have hH : ∀ v, H v = mlin Mᵀ (mlin M v) := fun v => mlin_mul _ _ v
  have hKT : ∀ v ∈ K, mlin T v = 0 := fun v hv => hv
  -- on the orthogonal complement of the kernel `M` and `T` agree
  have hMT : ∀ v ∈ Kᗮ, mlin M v = mlin T v := by
    intro v hv
    have hsub : mlin (M - T) v = 0 := by
      refine ext_inner_right ℝ fun w => ?_
      rw [mlin_inner, inner_zero_left, real_inner_comm]
      refine (Submodule.mem_orthogonal _ _).1 hv _ ?_
      show mlin T (mlin (M - T)ᵀ w) = 0
      rw [← mlin_mul, Matrix.transpose_sub, Matrix.mul_sub, e3, sub_self, mlin_apply, Matrix.zero_mulVec]; rfl
    have : mlin (M - T) v = mlin M v - mlin T v := by
      rw [mlin_apply, mlin_apply, mlin_apply, Matrix.sub_mulVec]; rfl
    rw [this] at hsub; exact sub_eq_zero.1 hsub
  have hrange : ∀ w : Point q, mlin Tᵀ w ∈ Kᗮ := by
    intro w
    refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
    rw [← mlin_inner, hKT u hu, inner_zero_left]
  have hHK : ∀ v ∈ K, H v ∈ K := by
    intro v hv
    show mlin T (H v) = 0
    rw [hH, ← mlin_mul, e3, mlin_mul, ← mlin_mul Tᵀ M, e2, mlin_mul, hKT v hv, map_zero, map_zero]
  have hHK' : ∀ v ∈ Kᗮ, H v ∈ Kᗮ := by
    intro v hv
    rw [hH, hMT v hv, ← mlin_mul, e4, mlin_mul]; exact hrange _
  have hHsymm : ∀ v w, ⟪H v, w⟫ = ⟪v, H w⟫ := fun v w => by
    show ⟪mlin (Mᵀ * M) v, w⟫ = ⟪v, mlin (Mᵀ * M) w⟫
    rw [mlin_inner, Matrix.transpose_mul, Matrix.transpose_transpose]
  let P : Point p →L[ℝ] Point p := Kᗮ.starProjection
  let c : ℝ := ‖H‖ + 1
  let A : Point p →L[ℝ] Point p := H + c • P
  have hA : (A : Point p →ₗ[ℝ] Point p).IsSymmetric := by
    intro v w
    show ⟪H v + c • P v, w⟫ = ⟪v, H w + c • P w⟫
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hHsymm]
    have : ⟪P v, w⟫ = ⟪v, P w⟫ := Submodule.starProjection_isSymmetric (K := Kᗮ) v w
    rw [this]; rfl
  obtain ⟨R, hR⟩ := exists_isEigenframe hA
  set lam := ordEig A with hlam
  -- every eigenvector lies in the kernel or in its complement
  have key : ∀ a, (c ≤ lam a → R a ∈ Kᗮ ∧ H (R a) = (lam a - c) • R a) ∧
      (lam a < c → R a ∈ K ∧ H (R a) = lam a • R a) := by
    intro a
    let v₂ := P (R a)
    let v₁ := R a - v₂
    have hv₂ : v₂ ∈ Kᗮ := Submodule.starProjection_apply_mem _ _
    have hv₁ : v₁ ∈ K := by
      have h := Submodule.sub_starProjection_mem_orthogonal (K := Kᗮ) (R a)
      rwa [Submodule.orthogonal_orthogonal] at h
    have hsum : v₁ + v₂ = R a := sub_add_cancel _ _
    have hAv : H v₁ + H v₂ + c • v₂ = lam a • v₁ + lam a • v₂ := by
      have h := hR.apply a
      have h' : H (R a) + c • v₂ = lam a • R a := h
      rw [← smul_add, hsum, ← map_add, hsum]; exact h'
    have h3 : H v₁ - lam a • v₁ ∈ K := K.sub_mem (hHK _ hv₁) (K.smul_mem _ hv₁)
    have h4 : H v₂ + c • v₂ - lam a • v₂ ∈ Kᗮ :=
      Kᗮ.sub_mem (Kᗮ.add_mem (hHK' _ hv₂) (Kᗮ.smul_mem _ hv₂)) (Kᗮ.smul_mem _ hv₂)
    have h5 : (H v₁ - lam a • v₁) + (H v₂ + c • v₂ - lam a • v₂) = 0 := by
      have : (H v₁ - lam a • v₁) + (H v₂ + c • v₂ - lam a • v₂) =
          (H v₁ + H v₂ + c • v₂) - (lam a • v₁ + lam a • v₂) := by abel
      rw [this, hAv, sub_self]
    have h6 : H v₁ - lam a • v₁ = 0 := by
      have h7 : H v₁ - lam a • v₁ ∈ Kᗮ := by
        rw [eq_neg_of_add_eq_zero_left h5]; exact Kᗮ.neg_mem h4
      have h8 := (Submodule.mem_orthogonal _ _).1 h7 _ h3
      exact inner_self_eq_zero.1 h8
    have h7 : H v₂ = (lam a - c) • v₂ := by
      rw [h6, zero_add] at h5
      rw [sub_smul, eq_sub_iff_add_eq]; exact sub_eq_zero.1 h5
    have h6' : H v₁ = lam a • v₁ := sub_eq_zero.1 h6
    constructor
    · intro hc
      have h0 : v₁ = 0 := by
        by_contra hne
        have h8 : ⟪H v₁, v₁⟫ = lam a * ‖v₁‖ ^ 2 := by
          rw [h6', inner_smul_left, real_inner_self_eq_norm_sq]; rfl
        have h9 : ⟪H v₁, v₁⟫ ≤ ‖H‖ * ‖v₁‖ ^ 2 := by
          calc ⟪H v₁, v₁⟫ ≤ ‖H v₁‖ * ‖v₁‖ := real_inner_le_norm _ _
            _ ≤ ‖H‖ * ‖v₁‖ * ‖v₁‖ := mul_le_mul_of_nonneg_right (H.le_opNorm _) (norm_nonneg _)
            _ = _ := by ring
        have h10 : 0 < ‖v₁‖ ^ 2 := by positivity
        have h11 : lam a ≤ ‖H‖ := le_of_mul_le_mul_right (h8 ▸ h9) h10
        have : c = ‖H‖ + 1 := rfl
        linarith
      have h8 : R a = v₂ := by rw [← hsum, h0, zero_add]
      exact ⟨by rw [h8]; exact hv₂, by rw [h8]; exact h7⟩
    · intro hc
      have h0 : v₂ = 0 := by
        by_contra hne
        have h8 : ⟪H v₂, v₂⟫ = (lam a - c) * ‖v₂‖ ^ 2 := by
          rw [h7, inner_smul_left, real_inner_self_eq_norm_sq]; rfl
        have h9 : ⟪H v₂, v₂⟫ = ‖mlin M v₂‖ ^ 2 := by
          rw [hH, mlin_inner, Matrix.transpose_transpose, real_inner_self_eq_norm_sq]
        have h10 : 0 < ‖v₂‖ ^ 2 := by positivity
        have h11 : 0 ≤ ‖mlin M v₂‖ ^ 2 := by positivity
        rw [← h9, h8] at h11
        have := nonneg_of_mul_nonneg_left h11 h10
        linarith
      have h8 : R a = v₁ := by rw [← hsum, h0, add_zero]
      exact ⟨by rw [h8]; exact hv₁, by rw [h8]; exact h6'⟩
  obtain ⟨r, hrp, hr⟩ := exists_initial (P := fun a => c ≤ lam a) fun a a' h h' => h'.trans (hR.antitone h)
  refine ⟨r, R, fun a => if a.val < r then lam a - c else lam a, hrp, hR.orthonormal, fun a ha => ?_, fun a ha => ?_,
    fun a => ?_, fun a a' ha haa' => ?_⟩
  · obtain ⟨h3, -⟩ := (key a).1 ((hr a).2 ha)
    refine ⟨fun h4 => ?_, hMT _ h3⟩
    have h5 := (Submodule.mem_orthogonal _ _).1 h3 (R a) h4
    exact hR.orthonormal.ne_zero a (inner_self_eq_zero.1 h5)
  · exact ((key a).2 (not_le.1 fun h => absurd ((hr a).1 h) (not_lt.2 ha))).1
  · rw [← hH]
    by_cases ha : a.val < r
    · simp only [ite_eq_left ha]; exact ((key a).1 ((hr a).2 ha)).2
    · simp only [ite_eq_right ha]; exact ((key a).2 (not_le.1 fun h => ha ((hr a).1 h))).2
  · have h3 : ¬ a.val < r := not_lt.2 ha
    have h4 : ¬ a'.val < r := not_lt.2 (ha.trans haa')
    simp only [ite_eq_right h3, ite_eq_right h4]; exact hR.antitone haa'

/-- **Lemma 7.1(a).** The normal form (7.4). The numbers `σ i` are the fitted singular values and the
numbers `s j`, in decreasing order, are the missed ones. -/
theorem exists_normal_bases {T M : Matrix (Fin q) (Fin p) ℝ} (h1 : (T - M) * Tᵀ = 0) (h2 : Tᵀ * (T - M) = 0) :
    ∃ (r : ℕ) (_ : r ≤ p) (_ : r ≤ q) (U : Matrix (Fin q) (Fin r ⊕ Fin (q - r)) ℝ)
      (V : Matrix (Fin p) (Fin r ⊕ Fin (p - r)) ℝ) (σ : Fin r → ℝ) (s : ℕ → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧ (∀ i, 0 < σ i) ∧ (∀ j, 0 ≤ s j) ∧ Antitone s ∧
        T = U * blk₀ (q - r) (p - r) σ * Vᵀ ∧ M = U * blk (q - r) (p - r) σ s * Vᵀ := by
  obtain ⟨r, v, h, hrp, hv, hT, hT0, hM, hanti⟩ := exists_adapted_frame h1 h2
  -- the images under `M` are orthogonal
  have hin : ∀ a a', ⟪mlin M (v a), mlin M (v a')⟫ = h a' * ⟪v a, v a'⟫ := fun a a' => by
    rw [mlin_inner, hM, inner_smul_right]
  have hnorm : ∀ a, ‖mlin M (v a)‖ ^ 2 = h a := fun a => by
    rw [← real_inner_self_eq_norm_sq, hin, real_inner_self_eq_norm_sq, hv.1 a]; ring
  let w : Fin p → Point q := fun a => ‖mlin M (v a)‖⁻¹ • mlin M (v a)
  have hw : ∀ a a', mlin M (v a) ≠ 0 → mlin M (v a') ≠ 0 → ⟪w a, w a'⟫ = if a = a' then 1 else 0 := by
    intro a a' ha ha'
    show ⟪‖mlin M (v a)‖⁻¹ • mlin M (v a), ‖mlin M (v a')‖⁻¹ • mlin M (v a')⟫ = _
    rw [inner_smul_left, inner_smul_right]
    by_cases hh : a = a'
    · subst hh
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, conj_trivial]
      have : ‖mlin M (v a)‖ ≠ 0 := norm_ne_zero_iff.2 ha
      field_simp
    · rw [ite_eq_right hh, hin, hv.2 hh]; simp
  -- there are at most `q` nonzero images
  have hcount : ∀ k (hk : k ≤ p), (∀ a : Fin p, a.val < k → mlin M (v a) ≠ 0) → k ≤ q := by
    intro k hk hne
    have ho : Orthonormal ℝ fun i : Fin k => w ⟨i.val, i.2.trans_le hk⟩ := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [hw _ _ (hne _ i.2) (hne _ j.2)]
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right hij, ite_eq_right]
        intro h; exact hij (Fin.ext (congrArg (fun z : Fin p => z.val) h))
    have := ho.linearIndependent.fintype_card_le_finrank
    rwa [Fintype.card_fin, finrank_euclideanSpace_fin] at this
  have hMne : ∀ a : Fin p, a.val < r → mlin M (v a) ≠ 0 := fun a ha => by rw [(hT a ha).2]; exact (hT a ha).1
  have hrq : r ≤ q := hcount r hrp hMne
  -- the singular values
  let σ : Fin r → ℝ := fun i => ‖mlin M (v ⟨i.val, i.2.trans_le hrp⟩)‖
  let s : ℕ → ℝ := fun j => if hj : r + j < p then ‖mlin M (v ⟨r + j, hj⟩)‖ else 0
  have hs : ∀ j (hj : r + j < p), s j = ‖mlin M (v ⟨r + j, hj⟩)‖ := fun j hj => dite_eq_left hj
  have hs0 : ∀ j, ¬ r + j < p → s j = 0 := fun j hj => dite_eq_right hj
  have hsnn : ∀ j, 0 ≤ s j := fun j => by
    by_cases hj : r + j < p
    · rw [hs j hj]; exact norm_nonneg _
    · rw [hs0 j hj]
  have hsanti : Antitone s := by
    intro j j' hjj
    by_cases hj' : r + j' < p
    · have hj : r + j < p := by omega
      rw [hs j hj, hs j' hj']
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [hnorm, hnorm]
      exact hanti _ _ (Nat.le_add_right r j) (Fin.mk_le_mk.2 (by omega))
    · rw [hs0 j' hj']; exact hsnn j
  -- the basis on the output side
  let u : Fin r ⊕ Fin (q - r) → Point q := Sum.elim (fun i => w ⟨i.val, i.2.trans_le hrp⟩)
    fun j => if hj : r + j.val < p then w ⟨r + j.val, hj⟩ else 0
  let S : Set (Fin r ⊕ Fin (q - r)) := {x | match x with
    | Sum.inl _ => True
    | Sum.inr j => s j.val ≠ 0}
  have hSr : ∀ j : Fin (q - r), Sum.inr j ∈ S → ∃ hj : r + j.val < p, mlin M (v ⟨r + j.val, hj⟩) ≠ 0 ∧
      u (Sum.inr j) = w ⟨r + j.val, hj⟩ := by
    intro j hj
    have hj' : s j.val ≠ 0 := hj
    have hjp : r + j.val < p := by
      by_contra hn; exact hj' (hs0 _ hn)
    refine ⟨hjp, fun h0 => hj' ?_, dite_eq_left hjp⟩
    rw [hs _ hjp, h0, norm_zero]
  have hu : Orthonormal ℝ (S.domRestrict u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨x, hx⟩ ⟨x', hx'⟩
    show ⟪u x, u x'⟫ = _
    rcases x with i | j <;> rcases x' with i' | j'
    · show ⟪w _, w _⟫ = _
      rw [hw _ _ (hMne _ i.2) (hMne _ i'.2)]
      by_cases hii : i = i'
      · subst hii; simp
      · rw [ite_eq_right, ite_eq_right]
        · intro h; exact hii (by simpa using h)
        · intro h; exact hii (Fin.ext (congrArg (fun z : Fin p => z.val) h))
    · obtain ⟨hj, h3, h4⟩ := hSr j' hx'
      rw [h4]
      show ⟪w _, w _⟫ = _
      rw [hw _ _ (hMne _ i.2) h3, ite_eq_right, ite_eq_right]
      · intro h; simp at h
      · intro h
        have h5 : i.val = r + j'.val := congrArg Fin.val h
        have := i.2; omega
    · obtain ⟨hj, h3, h4⟩ := hSr j hx
      rw [h4]
      show ⟪w _, w _⟫ = _
      rw [hw _ _ h3 (hMne _ i'.2), ite_eq_right, ite_eq_right]
      · intro h; simp at h
      · intro h
        have h5 : r + j.val = i'.val := congrArg Fin.val h
        have := i'.2; omega
    · obtain ⟨hj, h3, h4⟩ := hSr j hx
      obtain ⟨hj', h3', h4'⟩ := hSr j' hx'
      rw [h4, h4', hw _ _ h3 h3']
      by_cases hjj : j = j'
      · subst hjj; simp
      · rw [ite_eq_right, ite_eq_right]
        · intro h; exact hjj (by simpa using h)
        · intro h
          have h5 : r + j.val = r + j'.val := congrArg Fin.val h
          exact hjj (Fin.ext (by omega))
  obtain ⟨β, hβ⟩ := hu.exists_orthonormalBasis_extension_of_card_eq (by
    rw [finrank_euclideanSpace_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
  let U : Matrix (Fin q) (Fin r ⊕ Fin (q - r)) ℝ := Matrix.of fun i x => β x i
  let e : Fin r ⊕ Fin (p - r) → Fin p := Sum.elim (fun i => ⟨i.val, i.2.trans_le hrp⟩) fun j => ⟨r + j.val, by omega⟩
  have he : Function.Injective e := by
    rintro (i | j) (i' | j') hh
    · exact congrArg Sum.inl (Fin.ext (congrArg (fun z : Fin p => z.val) hh))
    · have h5 : i.val = r + j'.val := congrArg Fin.val hh
      have := i.2; omega
    · have h5 : r + j.val = i'.val := congrArg Fin.val hh
      have := i'.2; omega
    · have h5 : r + j.val = r + j'.val := congrArg Fin.val hh
      exact congrArg Sum.inr (Fin.ext (by omega))
  let V : Matrix (Fin p) (Fin r ⊕ Fin (p - r)) ℝ := Matrix.of fun i x => v (e x) i
  have hdot : ∀ {k : ℕ} (x y : Point k), ⟪x, y⟫ = ∑ i, x i * y i := fun x y => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hUU : Uᵀ * U = 1 := by
    ext x x'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h5 := orthonormal_iff_ite.1 β.orthonormal x x'
    rw [hdot] at h5
    exact h5
  have hVV : Vᵀ * V = 1 := by
    ext x x'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h5 := orthonormal_iff_ite.1 hv (e x) (e x')
    rw [hdot] at h5
    have h6 : (if e x = e x' then (1:ℝ) else 0) = if x = x' then 1 else 0 := by
      by_cases hx : x = x'
      · rw [hx]; simp
      · rw [ite_eq_right hx, ite_eq_right fun h => hx (he h)]
    rw [← h6]; exact h5
  have hsq : ∀ {k : ℕ} (hk : r ≤ k) (B : Matrix (Fin k) (Fin r ⊕ Fin (k - r)) ℝ), Bᵀ * B = 1 → B * Bᵀ = 1 := by
    intro k hk B hB
    let ε : Fin k ≃ Fin r ⊕ Fin (k - r) := (finCongr (by omega : k = r + (k - r))).trans finSumFinEquiv.symm
    have h5 : (Bᵀ).submatrix ε id * B.submatrix id ε = 1 := by
      rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hB, Matrix.submatrix_one_equiv]
    have h6 : B.submatrix id ε * (Bᵀ).submatrix ε id = 1 := mul_eq_one_comm.1 h5
    rwa [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id] at h6
  have hUU' := hsq hrq U hUU
  have hVV' := hsq hrp V hVV
  -- the columns of `M V` and of `T V`
  have hcol : ∀ (B : Matrix (Fin q) (Fin p) ℝ) i x, (B * V) i x = mlin B (v (e x)) i := fun B i x => rfl
  have hσu : ∀ i : Fin r, σ i • β (Sum.inl i) = mlin M (v ⟨i.val, i.2.trans_le hrp⟩) := by
    intro i
    rw [hβ (Sum.inl i) trivial]
    show ‖mlin M (v ⟨i.val, _⟩)‖ • (‖mlin M (v ⟨i.val, _⟩)‖⁻¹ • mlin M (v ⟨i.val, _⟩)) = _
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hMne ⟨i.val, _⟩ i.2)), one_smul]
  have hMV : M * V = U * blk (q - r) (p - r) σ s := by
    ext i x
    rw [hcol, Matrix.mul_apply, Fintype.sum_sum_type]
    rcases x with a | j
    · have h5 : ∀ l : Fin (q - r), blk (q - r) (p - r) σ s (Sum.inr l) (Sum.inl a) = 0 := fun _ => rfl
      have h6 : ∀ l : Fin r, blk (q - r) (p - r) σ s (Sum.inl l) (Sum.inl a) = Matrix.diagonal σ l a := fun _ => rfl
      simp only [h5, h6, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single a]
      · rw [Matrix.diagonal_apply_eq]
        have := congrArg (fun z : Point q => z i) (hσu a)
        simp only [PiLp.smul_apply, smul_eq_mul] at this
        show mlin M (v ⟨a.val, _⟩) i = β (Sum.inl a) i * σ a
        rw [← this]; ring
      · intro l _ hl; rw [Matrix.diagonal_apply_ne _ hl, mul_zero]
      · simp
    · have h5 : ∀ l : Fin r, blk (q - r) (p - r) σ s (Sum.inl l) (Sum.inr j) = 0 := fun _ => rfl
      have h6 : ∀ l : Fin (q - r), blk (q - r) (p - r) σ s (Sum.inr l) (Sum.inr j) = if l.val = j.val then s j.val else 0 :=
        fun _ => rfl
      simp only [h5, h6, mul_zero, Finset.sum_const_zero, zero_add]
      have hjp : r + j.val < p := by have := j.2; omega
      show mlin M (v ⟨r + j.val, _⟩) i = _
      by_cases hsj : s j.val = 0
      · have h7 : mlin M (v ⟨r + j.val, hjp⟩) = 0 := by
          rw [hs _ hjp] at hsj; exact norm_eq_zero.1 hsj
        rw [h7, hsj]; simp
      · -- the index is in range
        have hjq : j.val < q - r := by
          have h7 := hcount (r + j.val + 1) (by omega) fun a ha => by
            by_cases har : a.val < r
            · exact hMne a har
            · intro h0
              have h8 := hanti a ⟨r + j.val, hjp⟩ (not_lt.1 har) (Fin.mk_le_mk.2 (by omega) : (⟨a.val, a.2⟩ : Fin p) ≤ _)
              rw [← hnorm, ← hnorm, h0, norm_zero] at h8
              have h9 : ‖mlin M (v ⟨r + j.val, hjp⟩)‖ = 0 := by nlinarith [norm_nonneg (mlin M (v ⟨r + j.val, hjp⟩))]
              rw [← hs _ hjp] at h9; exact hsj h9
          omega
        rw [Finset.sum_eq_single ⟨j.val, hjq⟩]
        · rw [ite_eq_left rfl]
          show _ = β (Sum.inr ⟨j.val, hjq⟩) i * s j.val
          rw [hβ (Sum.inr ⟨j.val, hjq⟩) hsj]
          obtain ⟨hj, h3, h4⟩ := hSr ⟨j.val, hjq⟩ hsj
          rw [h4, hs _ hjp]
          show _ = (‖mlin M (v ⟨r + j.val, _⟩)‖⁻¹ • mlin M (v ⟨r + j.val, _⟩)) i * _
          rw [PiLp.smul_apply, smul_eq_mul]
          have : ‖mlin M (v ⟨r + j.val, hj⟩)‖ ≠ 0 := norm_ne_zero_iff.2 h3
          field_simp
        · intro l _ hl
          have : l.val ≠ j.val := fun h => hl (Fin.ext h)
          rw [ite_eq_right this, mul_zero]
        · simp
  have hTV : T * V = U * blk₀ (q - r) (p - r) σ := by
    ext i x
    rw [hcol, Matrix.mul_apply, Fintype.sum_sum_type]
    rcases x with a | j
    · have h5 : ∀ l : Fin (q - r), blk₀ (q - r) (p - r) σ (Sum.inr l) (Sum.inl a) = 0 := fun _ => rfl
      have h6 : ∀ l : Fin r, blk₀ (q - r) (p - r) σ (Sum.inl l) (Sum.inl a) = Matrix.diagonal σ l a := fun _ => rfl
      simp only [h5, h6, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single a]
      · rw [Matrix.diagonal_apply_eq]
        have := congrArg (fun z : Point q => z i) (hσu a)
        simp only [PiLp.smul_apply, smul_eq_mul] at this
        show mlin T (v ⟨a.val, _⟩) i = β (Sum.inl a) i * σ a
        rw [← (hT ⟨a.val, _⟩ a.2).2, ← this]; ring
      · intro l _ hl; rw [Matrix.diagonal_apply_ne _ hl, mul_zero]
      · simp
    · have h5 : ∀ l : Fin r, blk₀ (q - r) (p - r) σ (Sum.inl l) (Sum.inr j) = 0 := fun _ => rfl
      have h6 : ∀ l : Fin (q - r), blk₀ (q - r) (p - r) σ (Sum.inr l) (Sum.inr j) = 0 := fun _ => rfl
      simp only [h5, h6, mul_zero, Finset.sum_const_zero, add_zero]
      show mlin T (v ⟨r + j.val, _⟩) i = 0
      rw [hT0 ⟨r + j.val, _⟩ (Nat.le_add_right r _)]; rfl
  refine ⟨r, hrp, hrq, U, V, σ, s, hUU, hUU', hVV, hVV', fun i => norm_pos_iff.2 (hMne ⟨i.val, _⟩ i.2), hsnn, hsanti, ?_, ?_⟩
  · rw [← hTV, Matrix.mul_assoc, hVV', Matrix.mul_one]
  · rw [← hMV, Matrix.mul_assoc, hVV', Matrix.mul_one]

end LinearFlow
