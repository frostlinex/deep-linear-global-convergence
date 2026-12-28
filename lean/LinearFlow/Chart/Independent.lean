module

public import LinearFlow.Chart.Directions
public import LinearFlow.Network.Family

/-!
# Independence of the coordinates at the critical point

`exists_direction`: at the critical point the derivatives of the fitted coordinates (on the slice) and of the
residual factors can be prescribed at the same time, by a direction in which the slice equations hold to
first order.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient

noncomputable section
namespace LinearFlow

variable {d b : ℕ → ℕ} {L r m : ℕ} {U : Matrix (Fin (d (L + 1))) (Fin r ⊕ Fin (b (L + 1))) ℝ}
  {V : Matrix (Fin (d 0)) (Fin r ⊕ Fin (b 0)) ℝ} {σ : Fin r → ℝ} {s : ℕ → ℝ}
  {E : ∀ i, Matrix (Fin (d i)) (Fin (b i)) ℝ} {D : ∀ i, Matrix (Fin (b i)) (Fin (d i)) ℝ}

/-- The matrix with the lower right block replaced by zero. -/
def cut (r bo bi : ℕ) : BM r bo bi →ₗ[ℝ] BM r bo bi where
  toFun T := Matrix.fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₁ 0
  map_add' A B := by
    ext (i | i) (j | j) <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁]
  map_smul' c A := by
    ext (i | i) (j | j) <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁]

theorem cut_apply {bo bi : ℕ} (T : BM r bo bi) :
    cut r bo bi T = Matrix.fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₁ 0 := rfl

theorem cut_of_mem {bo bi : ℕ} {A : BM r bo bi} (hA : A ∈ slice bo bi σ s) : cut r bo bi A = A := by
  ext (i | i) (j | j)
  · rfl
  · rfl
  · rfl
  · exact (hA.1 i j).symm

/-- The coordinates of the fitted blocks. -/
def yfit (U : Matrix (Fin (d (L + 1))) (Fin r ⊕ Fin (b (L + 1))) ℝ) (V : Matrix (Fin (d 0)) (Fin r ⊕ Fin (b 0)) ℝ)
    (σ : Fin r → ℝ) (ℓ : BM r (b (L + 1)) (b 0) →ₗ[ℝ] (Fin m → ℝ)) (W : Point (nPar d (L + 1))) : Fin m → ℝ :=
  ℓ (cut r (b (L + 1)) (b 0) (tb U V W - blk₀ (b (L + 1)) (b 0) σ))

/-- A linear function of a matrix with analytic entries is analytic. -/
theorem AMat.linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a c : Type*} [Fintype a] [Fintype c]
    [DecidableEq a] [DecidableEq c] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : F → Matrix a c ℝ} {x : F} (hM : AMat M x) (ℓ : Matrix a c ℝ →ₗ[ℝ] G) : AnalyticAt ℝ (fun z => ℓ (M z)) x := by
  have h1 : (fun z => ℓ (M z)) = fun z => ∑ i, ∑ j, M z i j • ℓ (Matrix.single i j 1) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (M z)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h1]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => (hM i j).smul analyticAt_const

theorem analyticAt_yfit (ℓ : BM r (b (L + 1)) (b 0) →ₗ[ℝ] (Fin m → ℝ)) (W : Point (nPar d (L + 1))) :
    AnalyticAt ℝ (yfit U V σ ℓ) W :=
  ((amat_tb W).sub (AMat.const _)).linear (ℓ ∘ₗ cut r (b (L + 1)) (b 0))

theorem zc_congr {N : ℕ} {A A' : Chain d} {κ : Matrix (Fin (d 0)) (Fin (d N)) ℝ} (h : ∀ i < N, A i = A' i) {i : ℕ} (hi : i < N)
    {E : ∀ i, Matrix (Fin (d i)) (Fin (b i)) ℝ} {D : ∀ i, Matrix (Fin (b i)) (Fin (d i)) ℝ} :
    zc N E D A κ i = zc N E D A' κ i := by
  have hp : ∀ j ≤ N, prj 1 N A κ j = prj 1 N A' κ j := fun j hj => by
    rw [prj, prj, pre_congr fun k hk => h k (hk.trans_le hj), suf_congr hj h]
  rw [zc, zc, gm, gm, hp _ hi, hp _ hi.le, h i hi]

variable {Wc : Point (nPar d (L + 1))}

/-- If `κ T' = κ T` and `T' κ = T κ`, the fitted blocks of `T'` and `T` agree. -/
theorem fitted_const (hfit : (tb U V Wc).toBlocks₁₁.det ≠ 0) {W' : Point (nPar d (L + 1))}
    (h1 : kw U V Wc * seg (fac W') 0 (L + 1) = kw U V Wc * seg (fac Wc) 0 (L + 1))
    (h2 : seg (fac W') 0 (L + 1) * kw U V Wc = seg (fac Wc) 0 (L + 1) * kw U V Wc) :
    (tb U V W').toBlocks₁₁ = (tb U V Wc).toBlocks₁₁ ∧ (tb U V W').toBlocks₁₂ = (tb U V Wc).toBlocks₁₂ ∧
      (tb U V W').toBlocks₂₁ = (tb U V Wc).toBlocks₂₁ := by
  have hdet : (U.toCols₁ᵀ * seg (fac Wc) 0 (L + 1) * V.toCols₁).det ≠ 0 := by rwa [(tb_blocks Wc).1] at hfit
  have hrow : U.toCols₁ᵀ * seg (fac W') 0 (L + 1) = U.toCols₁ᵀ * seg (fac Wc) 0 (L + 1) := by
    have e : U.toCols₁ᵀ * seg (fac Wc) 0 (L + 1) * kw U V Wc = U.toCols₁ᵀ := mul_kap hdet
    calc U.toCols₁ᵀ * seg (fac W') 0 (L + 1)
        = U.toCols₁ᵀ * seg (fac Wc) 0 (L + 1) * (kw U V Wc * seg (fac W') 0 (L + 1)) := by
          conv_lhs => rw [← e]
          simp only [Matrix.mul_assoc]
      _ = U.toCols₁ᵀ * seg (fac Wc) 0 (L + 1) * kw U V Wc * seg (fac Wc) 0 (L + 1) := by
          rw [h1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [e]
  have hcol : seg (fac W') 0 (L + 1) * V.toCols₁ = seg (fac Wc) 0 (L + 1) * V.toCols₁ := by
    have e : kw U V Wc * seg (fac Wc) 0 (L + 1) * V.toCols₁ = V.toCols₁ := kap_mul hdet
    calc seg (fac W') 0 (L + 1) * V.toCols₁
        = seg (fac W') 0 (L + 1) * kw U V Wc * (seg (fac Wc) 0 (L + 1) * V.toCols₁) := by
          conv_lhs => rw [← e]
          simp only [Matrix.mul_assoc]
      _ = seg (fac Wc) 0 (L + 1) * (kw U V Wc * seg (fac Wc) 0 (L + 1) * V.toCols₁) := by
          rw [h2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [e]
  refine ⟨?_, ?_, ?_⟩
  · rw [(tb_blocks W').1, (tb_blocks Wc).1, hrow]
  · rw [(tb_blocks W').2.1, (tb_blocks Wc).2.1, hrow]
  · rw [(tb_blocks W').2.2.1, (tb_blocks Wc).2.2.1, Matrix.mul_assoc, hcol, ← Matrix.mul_assoc]

/-- Changing one residual factor. -/
theorem dir_residual (hc : tb U V Wc = blk₀ (b (L + 1)) (b 0) σ) (hfit : (tb U V Wc).toBlocks₁₁.det ≠ 0)
    (hg : ∀ i ≤ L + 1, gm (L + 1) E D (fac Wc) (kw U V Wc) i = 1) (ℓ : BM r (b (L + 1)) (b 0) →ₗ[ℝ] (Fin m → ℝ))
    {l : ℕ} (hl : l < L + 1) (B : Matrix (Fin (b (l + 1))) (Fin (b l)) ℝ) :
    ∃ ξ : Point (nPar d (L + 1)), fderiv ℝ (slc U V σ s) (Wc, 0) (ξ, 0) = 0 ∧ fderiv ℝ (yfit U V σ ℓ) Wc ξ = 0 ∧
      fderiv ℝ (zmap U V E D) Wc ξ = vec (L + 1) (one l B) := by
  set κ := kw U V Wc with hκdef
  have hκ : κ * pre 1 (fac Wc) (L + 1) * κ = κ := kw_mul_kw hfit
  have hG : ChartGood U V E D Wc := ⟨hfit, fun i hi => by rw [← hκdef, hg i hi, Matrix.det_one]; exact one_ne_zero⟩
  have hdet : (U.toCols₁ᵀ * seg (fac Wc) 0 (L + 1) * V.toCols₁).det ≠ 0 := by
    have := hfit
    rwa [(tb_blocks Wc).1] at this
  let P : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ :=
    prj 1 (L + 1) (fac Wc) κ (l + 1) * (E (l + 1) * B * D l) * prj 1 (L + 1) (fac Wc) κ l
  let ξ : Point (nPar d (L + 1)) := vec (L + 1) (one l P)
  let A : ℝ → Chain d := fun t => bump 1 (L + 1) (fac Wc) κ l (E (l + 1) * (t • B) * D l)
  have hfac : ∀ (t : ℝ) (i : ℕ), i < L + 1 → fac (Wc + t • ξ) i = A t i := by
    intro t i hi
    rw [fac_add_smul _ _ _ hi, Pi.add_apply, Pi.smul_apply]
    show _ = (fac Wc + one l (prj 1 (L + 1) (fac Wc) κ (l + 1) * (E (l + 1) * (t • B) * D l) *
      prj 1 (L + 1) (fac Wc) κ l)) i
    rw [Pi.add_apply]
    have : one l (prj 1 (L + 1) (fac Wc) κ (l + 1) * (E (l + 1) * (t • B) * D l) * prj 1 (L + 1) (fac Wc) κ l) =
        t • one l P := by
      rw [smul_one]; simp only [P, Matrix.mul_smul, Matrix.smul_mul]
    rw [this]; rfl
  have hT : ∀ t : ℝ, seg (fac (Wc + t • ξ)) 0 (L + 1) = pre 1 (A t) (L + 1) := fun t => by
    rw [pre_one]; exact seg_congr (fun i _ hi => hfac t i hi) (Nat.zero_le _)
  have h1 : ∀ t : ℝ, κ * seg (fac (Wc + t • ξ)) 0 (L + 1) = κ * seg (fac Wc) 0 (L + 1) := fun t => by
    rw [hT, kap_mul_pre_bump _ hκ hl, pre_one]
  have h2 : ∀ t : ℝ, seg (fac (Wc + t • ξ)) 0 (L + 1) * κ = seg (fac Wc) 0 (L + 1) * κ := fun t => by
    rw [hT, pre_bump_mul _ hκ hl, pre_one]
  have hkw : ∀ t : ℝ, kw U V (Wc + t • ξ) = κ := fun t => (kap_congr hdet (h1 t)).2
  -- the fitted blocks do not change
  have hfitted := fun t : ℝ => fitted_const hfit (h1 t) (h2 t)
  have hcut : ∀ t : ℝ, cut r (b (L + 1)) (b 0) (tb U V (Wc + t • ξ)) = cut r (b (L + 1)) (b 0) (tb U V Wc) := by
    intro t
    obtain ⟨e1, e2, e3⟩ := hfitted t
    rw [cut_apply, cut_apply, e1, e2, e3]
  have h12 : ∀ (t : ℝ) i j, tb U V (Wc + t • ξ) (Sum.inl i) (Sum.inr j) = 0 := fun t i j => by
    have e := congrFun (congrFun (hfitted t).2.1 i) j
    rw [hc] at e; exact e
  have h21 : ∀ (t : ℝ) i j, tb U V (Wc + t • ξ) (Sum.inr i) (Sum.inl j) = 0 := fun t i j => by
    have e := congrFun (congrFun (hfitted t).2.2 i) j
    rw [hc] at e; exact e
  refine ⟨ξ, ?_, ?_, ?_⟩
  · refine fderiv_line (analyticAt_slc _).differentiableAt ?_
    have e : (fun t : ℝ => slc U V σ s ((Wc, 0) + t • (ξ, (0 : Fin r × Fin (b 0) → ℝ)))) = fun _ => 0 := by
      funext t q
      rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
      by_cases ht : Tie (b (L + 1)) (b 0) σ s q.1 q.2.val
      · rw [slc_tie ht]
        show rotT σ s 0 (tb U V (Wc + t • ξ)) _ _ + rotT σ s 0 (tb U V (Wc + t • ξ)) _ _ = 0
        rw [rotT_zero, h12, h21, add_zero]
      · rw [slc_not ht]
    rw [e]; exact hasDerivAt_const _ _
  · refine fderiv_line (analyticAt_yfit ℓ Wc).differentiableAt ?_
    have e : (fun t : ℝ => yfit U V σ ℓ (Wc + t • ξ)) = fun _ => yfit U V σ ℓ Wc := by
      funext t
      show ℓ (cut r (b (L + 1)) (b 0) (_ - _)) = ℓ (cut r (b (L + 1)) (b 0) (_ - _))
      rw [map_sub (cut r (b (L + 1)) (b 0)), map_sub (cut r (b (L + 1)) (b 0)), hcut]
    rw [e]; exact hasDerivAt_const _ _
  · refine fderiv_line (analyticAt_zmap hG).differentiableAt ?_
    have e : ∀ t : ℝ, zmap U V E D (Wc + t • ξ) = zmap U V E D Wc + t • vec (L + 1) (one l B) := by
      intro t
      refine ext_idx fun i hi a c => ?_
      rw [zmap, vec_apply _ hi, hkw, zc_congr (hfac t) hi,
        zc_bump hκ hl (by rw [hg _ hl, Matrix.det_one]; exact one_ne_zero) (t • B) hi, hg l hl.le, Matrix.mul_one,
        PiLp.add_apply, PiLp.smul_apply, vec_apply _ hi, zmap, vec_apply _ hi, ← smul_one]
      rfl
    simp only [e]
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (vec (L + 1) (one l B))).const_add (zmap U V E D Wc)

/-- Changing the fitted blocks inside the slice. -/
theorem dir_fitted (hL : 1 ≤ L) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i)
    (hc : tb U V Wc = blk₀ (b (L + 1)) (b 0) σ) (ℓ : BM r (b (L + 1)) (b 0) →ₗ[ℝ] (Fin m → ℝ))
    {A : BM r (b (L + 1)) (b 0)} (hA : A ∈ slice (b (L + 1)) (b 0) σ s) :
    ∃ η : Point (nPar d (L + 1)), fderiv ℝ (slc U V σ s) (Wc, 0) (η, 0) = 0 ∧ fderiv ℝ (yfit U V σ ℓ) Wc η = ℓ A := by
  let S : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal σ
  let S' : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun i => (σ i)⁻¹
  have hS1 : S' * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hσ i).ne'
  have hS2 : S * S' = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hσ i).ne'
  let Ko : Matrix (Fin r ⊕ Fin (b (L + 1))) (Fin r ⊕ Fin (b (L + 1))) ℝ :=
    Matrix.fromBlocks (A.toBlocks₁₁ * S') 0 (A.toBlocks₂₁ * S') 0
  let Ki : Matrix (Fin r ⊕ Fin (b 0)) (Fin r ⊕ Fin (b 0)) ℝ := Matrix.fromBlocks 0 (S' * A.toBlocks₁₂) 0 0
  have hsum : Ko * blk₀ (b (L + 1)) (b 0) σ + blk₀ (b (L + 1)) (b 0) σ * Ki = A := by
    have e1 : Ko * blk₀ (b (L + 1)) (b 0) σ = Matrix.fromBlocks A.toBlocks₁₁ 0 A.toBlocks₂₁ 0 := by
      rw [blk₀, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, add_zero]
      rw [Matrix.mul_assoc, Matrix.mul_assoc]
      show Matrix.fromBlocks (A.toBlocks₁₁ * (S' * S)) 0 (A.toBlocks₂₁ * (S' * S)) 0 = _
      rw [hS1, Matrix.mul_one, Matrix.mul_one]
    have e2 : blk₀ (b (L + 1)) (b 0) σ * Ki = Matrix.fromBlocks 0 A.toBlocks₁₂ 0 0 := by
      rw [blk₀, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
      rw [← Matrix.mul_assoc]
      show Matrix.fromBlocks 0 (S * S' * A.toBlocks₁₂) 0 0 = _
      rw [hS2, Matrix.one_mul]
    rw [e1, e2, Matrix.fromBlocks_add]
    simp only [add_zero, zero_add]
    conv_rhs => rw [← Matrix.fromBlocks_toBlocks A, toBlocks₂₂_of_mem hA]
  set X := Ko * blk₀ (b (L + 1)) (b 0) σ * Ki with hX
  let η : Point (nPar d (L + 1)) :=
    vec (L + 1) (one L (U * Ko * Uᵀ * fac Wc L) + one 0 (fac Wc 0 * (V * Ki * Vᵀ)))
  have hfac : ∀ (t : ℝ) (i : ℕ), i < L + 1 →
      fac (Wc + t • η) i = rotA (1 + t • (U * Ko * Uᵀ)) (1 + t • (V * Ki * Vᵀ)) (fac Wc) i := by
    intro t i hi
    rw [fac_add_smul _ _ _ hi, Pi.add_apply, Pi.smul_apply, Pi.add_apply]
    by_cases h : i = L
    · subst h
      rw [one_same, one_ne (by omega : i ≠ 0), add_zero, rotA_last, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    · rw [one_ne h, zero_add, rotA_of_ne _ _ _ h]
      cases i with
      | zero => rw [one_same, hat_zero, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
      | succ i => rw [one_ne (Nat.succ_ne_zero i), smul_zero, add_zero, hat_succ]
  have htb : ∀ t : ℝ, tb U V (Wc + t • η) = blk₀ (b (L + 1)) (b 0) σ + t • A + t ^ 2 • X := by
    intro t
    have e1 : seg (fac (Wc + t • η)) 0 (L + 1) =
        (1 + t • (U * Ko * Uᵀ)) * seg (fac Wc) 0 (L + 1) * (1 + t • (V * Ki * Vᵀ)) := by
      rw [seg_congr (fun i _ hi => hfac t i hi) (Nat.zero_le _), seg_rotA hL]
    have e2 : Uᵀ * (1 + t • (U * Ko * Uᵀ)) = (1 + t • Ko) * Uᵀ := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    have e3 : (1 + t • (V * Ki * Vᵀ)) * V = V * (1 + t • Ki) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
        Matrix.mul_assoc (V * Ki), hV, Matrix.mul_one]
    have e4 : tb U V (Wc + t • η) = (1 + t • Ko) * tb U V Wc * (1 + t • Ki) := by
      rw [tb, e1, tb]
      calc Uᵀ * ((1 + t • (U * Ko * Uᵀ)) * seg (fac Wc) 0 (L + 1) * (1 + t • (V * Ki * Vᵀ))) * V
          = Uᵀ * (1 + t • (U * Ko * Uᵀ)) * seg (fac Wc) 0 (L + 1) * ((1 + t • (V * Ki * Vᵀ)) * V) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [e2, e3]; simp only [Matrix.mul_assoc]
    rw [e4, hc, hX, ← hsum]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_smul]
    rw [sq]; abel
  have hsq : ∀ c : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 * c) 0 0 := fun c => by
    simpa using (hasDerivAt_pow 2 (0:ℝ)).mul_const c
  refine ⟨η, ?_, ?_⟩
  · refine fderiv_line (analyticAt_slc _).differentiableAt ?_
    refine hasDerivAt_pi.2 fun q => ?_
    have e : ∀ t : ℝ, ((Wc, (0 : Fin r × Fin (b 0) → ℝ)) + t • (η, (0 : Fin r × Fin (b 0) → ℝ))) = (Wc + t • η, 0) :=
      fun t => by rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    by_cases ht : Tie (b (L + 1)) (b 0) σ s q.1 q.2.val
    · have h1 := hA.2 q.1 q.2.val ht
      have e1 : (fun t : ℝ => slc U V σ s ((Wc, 0) + t • (η, (0 : Fin r × Fin (b 0) → ℝ))) q) =
          fun t => t ^ 2 * (X (Sum.inr ⟨q.2.val, ht.2.1⟩) (Sum.inl q.1) + X (Sum.inl q.1) (Sum.inr q.2)) := by
        funext t
        rw [e, slc_tie ht]
        show rotT σ s 0 (tb U V (Wc + t • η)) _ _ + rotT σ s 0 (tb U V (Wc + t • η)) _ _ = _
        rw [rotT_zero, htb]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have e2 : blk₀ (b (L + 1)) (b 0) σ (Sum.inr ⟨q.2.val, ht.2.1⟩) (Sum.inl q.1) = 0 := rfl
        have e3 : blk₀ (b (L + 1)) (b 0) σ (Sum.inl q.1) (Sum.inr q.2) = 0 := rfl
        rw [e2, e3]
        linear_combination t * h1
      rw [e1]; exact hsq _
    · simp only [e, slc_not ht]
      exact hasDerivAt_const _ _
  · refine fderiv_line (analyticAt_yfit ℓ Wc).differentiableAt ?_
    have e : (fun t : ℝ => yfit U V σ ℓ (Wc + t • η)) =
        fun t => t • ℓ A + t ^ 2 • ℓ (cut r (b (L + 1)) (b 0) X) := by
      funext t
      rw [yfit, htb]
      have e1 : blk₀ (b (L + 1)) (b 0) σ + t • A + t ^ 2 • X - blk₀ (b (L + 1)) (b 0) σ = t • A + t ^ 2 • X := by abel
      rw [e1, map_add, map_smul, map_smul, cut_of_mem hA, map_add, map_smul, map_smul]
    rw [e]
    have h1 := ((hasDerivAt_id (0:ℝ)).smul_const (ℓ A)).fun_add
      ((hasDerivAt_pow 2 (0:ℝ)).smul_const (ℓ (cut r (b (L + 1)) (b 0) X)))
    simpa using h1

theorem vec_eq_sum {N : ℕ} (C : Chain b) : vec N C = ∑ l : Fin N, vec N (one l.val (C l.val)) := by
  refine ext_idx fun i hi a c => ?_
  rw [vec_apply _ hi]
  have h1 : (∑ l : Fin N, vec N (one l.val (C l.val)) : Point (nPar b N)) (idxEquiv b N ⟨⟨i, hi⟩, a, c⟩) =
      ∑ l : Fin N, vec N (one l.val (C l.val)) (idxEquiv b N ⟨⟨i, hi⟩, a, c⟩) := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [h1, Finset.sum_eq_single ⟨i, hi⟩]
  · rw [vec_apply _ hi, one_same]
  · intro l _ hl
    have : i ≠ l.val := fun h => hl (Fin.ext h.symm)
    rw [vec_apply _ hi, one_ne this]; rfl
  · simp

/-- **Independence of the coordinates.** -/
theorem exists_direction (hL : 1 ≤ L) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 < σ i)
    (hc : tb U V Wc = blk₀ (b (L + 1)) (b 0) σ) (hfit : (tb U V Wc).toBlocks₁₁.det ≠ 0)
    (hg : ∀ i ≤ L + 1, gm (L + 1) E D (fac Wc) (kw U V Wc) i = 1) (ℓ : BM r (b (L + 1)) (b 0) →ₗ[ℝ] (Fin m → ℝ))
    {A : BM r (b (L + 1)) (b 0)} (hA : A ∈ slice (b (L + 1)) (b 0) σ s) (ζ : Point (nPar b (L + 1))) :
    ∃ w : Point (nPar d (L + 1)), fderiv ℝ (slc U V σ s) (Wc, 0) (w, 0) = 0 ∧ fderiv ℝ (yfit U V σ ℓ) Wc w = ℓ A ∧
      fderiv ℝ (zmap U V E D) Wc w = ζ := by
  obtain ⟨η, h1, h2⟩ := dir_fitted hL hU hV hσ hc ℓ hA
  let C : Chain b := fac (ζ - fderiv ℝ (zmap U V E D) Wc η)
  choose ξ h3 h4 h5 using fun l : Fin (L + 1) => dir_residual (E := E) (D := D) (s := s) hc hfit hg ℓ l.2 (C l.val)
  refine ⟨η + ∑ l, ξ l, ?_, ?_, ?_⟩
  · have e : ((η + ∑ l, ξ l, 0) : Point (nPar d (L + 1)) × (Fin r × Fin (b 0) → ℝ)) = (η, 0) + ∑ l, (ξ l, 0) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    rw [e, map_add, h1, zero_add, map_sum]
    exact Finset.sum_eq_zero fun l _ => h3 l
  · rw [map_add, h2, map_sum, Finset.sum_eq_zero fun l _ => h4 l, add_zero]
  · rw [map_add, map_sum, Finset.sum_congr rfl fun l _ => h5 l, ← vec_eq_sum, vec_fac]; abel

end LinearFlow
