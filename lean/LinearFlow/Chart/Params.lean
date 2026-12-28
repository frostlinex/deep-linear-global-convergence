module

public import LinearFlow.Chart.Form

/-!
# The parameters after a rotation

`tb W = Uᵀ T(W) V` is the product in the bases of (7.4), and `rho (W, θ)` are the parameters after the
rotation with the angles `θ`. The map `slc` measures the deviation of `rho (W, θ)` from the slice.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient

noncomputable section
namespace LinearFlow

/-- The derivative in a direction, from the derivative along a line. -/
theorem fderiv_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x v : E} {w : F} (hf : DifferentiableAt ℝ f x) (h : HasDerivAt (fun t : ℝ => f (x + t • v)) w 0) :
    fderiv ℝ f x v = w := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • v) := by simpa using hf.hasFDerivAt
  exact (h2.comp_hasDerivAt (0:ℝ) h1).unique h

variable {d b : ℕ → ℕ} {L r : ℕ}

/-- The chain with the last factor multiplied by `P` and the first one by `R`. -/
def rotA (P : Matrix (Fin (d (L + 1))) (Fin (d (L + 1))) ℝ) (R : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) (A : Chain d) :
    Chain d := Function.update (hat R A) L (P * A L)

theorem rotA_last (P : Matrix (Fin (d (L + 1))) (Fin (d (L + 1))) ℝ) (R : Matrix (Fin (d 0)) (Fin (d 0)) ℝ)
    (A : Chain d) : rotA P R A L = P * A L := Function.update_self ..

theorem rotA_of_ne (P : Matrix (Fin (d (L + 1))) (Fin (d (L + 1))) ℝ) (R : Matrix (Fin (d 0)) (Fin (d 0)) ℝ)
    (A : Chain d) {i : ℕ} (h : i ≠ L) : rotA P R A i = hat R A i := Function.update_of_ne h ..

theorem seg_rotA (hL : 1 ≤ L) (P : Matrix (Fin (d (L + 1))) (Fin (d (L + 1))) ℝ)
    (R : Matrix (Fin (d 0)) (Fin (d 0)) ℝ) (A : Chain d) :
    seg (rotA P R A) 0 (L + 1) = P * seg A 0 (L + 1) * R := by
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  rw [seg_succ _ (Nat.zero_le _), rotA_last, seg_congr (fun i _ hi => rotA_of_ne P R A hi.ne) (Nat.zero_le _),
    seg_hat, seg_succ A (Nat.zero_le (l + 1))]
  simp only [Matrix.mul_assoc]

theorem rotA_one (A : Chain d) : rotA (L := L) 1 1 A = A := by
  have h1 : hat 1 A = A := by
    funext i
    cases i with
    | zero => rw [hat_zero, Matrix.mul_one]
    | succ i => rw [hat_succ]
  rw [rotA, h1, Matrix.one_mul, Function.update_eq_self]

variable (U : Matrix (Fin (d (L + 1))) (Fin r ⊕ Fin (b (L + 1))) ℝ) (V : Matrix (Fin (d 0)) (Fin r ⊕ Fin (b 0)) ℝ)
  (σ : Fin r → ℝ) (s : ℕ → ℝ)

/-- The product in the bases of (7.4). -/
def tb (W : Point (nPar d (L + 1))) : BM r (b (L + 1)) (b 0) := Uᵀ * seg (fac W) 0 (L + 1) * V

/-- The rotated parameters. -/
def rho (z : Point (nPar d (L + 1)) × (Fin r × Fin (b 0) → ℝ)) : Point (nPar d (L + 1)) :=
  vec (L + 1) (rotA (U * (cay (gen (b (L + 1)) (b (L + 1)) σ s z.2))ᵀ * Uᵀ)
    (V * cay (gen (b (L + 1)) (b 0) σ s z.2) * Vᵀ) (fac z.1))

variable {U V σ s}

theorem seg_fac_vec (A : Chain d) : seg (fac (vec (L + 1) A)) 0 (L + 1) = seg A 0 (L + 1) :=
  seg_congr (fun _ _ hi => fac_vec A hi) (Nat.zero_le _)

theorem tb_rho (hL : 1 ≤ L) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (z : Point (nPar d (L + 1)) × (Fin r × Fin (b 0) → ℝ)) :
    tb U V (rho U V σ s z) = rotT σ s z.2 (tb U V z.1) := by
  rw [tb, rho, seg_fac_vec, seg_rotA hL, rotT, tb]
  calc Uᵀ * (U * (cay (gen (b (L + 1)) (b (L + 1)) σ s z.2))ᵀ * Uᵀ * seg (fac z.1) 0 (L + 1) *
          (V * cay (gen (b (L + 1)) (b 0) σ s z.2) * Vᵀ)) * V
      = (Uᵀ * U) * (cay (gen (b (L + 1)) (b (L + 1)) σ s z.2))ᵀ * (Uᵀ * seg (fac z.1) 0 (L + 1) * V) *
          cay (gen (b (L + 1)) (b 0) σ s z.2) * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]

theorem rho_zero (hU : U * Uᵀ = 1) (hV : V * Vᵀ = 1) (W : Point (nPar d (L + 1))) :
    rho U V σ s (W, 0) = W := by
  rw [rho]
  simp only [gen_zero, cay_zero, Matrix.transpose_one, Matrix.mul_one, hU, hV]
  rw [rotA_one, vec_fac]

/-! ### Analyticity -/

theorem amat_seg {N : ℕ} (k l : ℕ) (W : Point (nPar d N)) :
    AMat (fun W : Point (nPar d N) => seg (fac W) k l) W :=
  (polyClosed_analyticAt W).mat_seg k l

theorem amat_fac {N : ℕ} (i : ℕ) (W : Point (nPar d N)) : AMat (fun W : Point (nPar d N) => fac W i) W :=
  (polyClosed_analyticAt W).mat_fac i

theorem amat_tb (W : Point (nPar d (L + 1))) : AMat (tb (r := r) U V) W :=
  ((AMat.const Uᵀ).mul (amat_seg 0 (L + 1) W)).mul (AMat.const V)

theorem amat_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {bo bi : ℕ} (c : ℕ) {f : E → Fin r × Fin bi → ℝ}
    {x : E} (hf : AnalyticAt ℝ f x) : AMat (fun z => gen bo c σ s (f z)) x := by
  have h1 : ∀ i j, AnalyticAt ℝ (fun z => ang bo σ s (f z) i j) x := by
    intro i j
    by_cases h : Tie bo bi σ s i j
    · simp only [ang_of_tie h]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r × Fin bi => ℝ) (i, ⟨j, h.1⟩)).analyticAt _).comp hf
    · simp only [ang_eq_zero h]; exact analyticAt_const
  exact AMat.fromBlocks (AMat.const 0) (AMat.neg fun i j => h1 i j.val) (AMat.transpose fun i j => h1 i j.val)
    (AMat.const 0)

theorem amat_cay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {bo bi : ℕ} (c : ℕ) {f : E → Fin r × Fin bi → ℝ}
    {x : E} (hf : AnalyticAt ℝ f x) : AMat (fun z => cay (gen bo c σ s (f z))) x :=
  (AMat.inv ((AMat.const 1).sub (amat_gen c hf)) (det_one_sub_ne_zero (gen_skew c _))).mul
    ((AMat.const 1).add (amat_gen c hf))

/-- A map into the parameter space is analytic if all factors are. -/
theorem analyticAt_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {A : E → Chain d} {x : E}
    (h : ∀ i < N, AMat (fun z => A z i) x) : AnalyticAt ℝ (fun z => vec N (A z)) x := by
  have h1 : AnalyticAt ℝ (fun z k => vec N (A z) k) x := by
    refine AnalyticAt.pi fun k => ?_
    obtain ⟨⟨⟨i, hi⟩, a, c⟩, rfl⟩ := (idxEquiv d N).surjective k
    simp only [vec_apply _ hi]
    exact h i hi a c
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (nPar d N) => ℝ).symm :
    (Fin (nPar d N) → ℝ) →L[ℝ] Point (nPar d N)).analyticAt _ |>.comp h1

theorem analyticAt_rho (z : Point (nPar d (L + 1)) × (Fin r × Fin (b 0) → ℝ)) : AnalyticAt ℝ (rho U V σ s) z := by
  have hfst : ∀ i, AMat (fun z : Point (nPar d (L + 1)) × (Fin r × Fin (b 0) → ℝ) => fac z.1 i) z := fun i =>
    (amat_fac i z.1).comp (f := Prod.fst) analyticAt_fst
  have hP : AMat (fun z : Point (nPar d (L + 1)) × (Fin r × Fin (b 0) → ℝ) =>
      U * (cay (gen (b (L + 1)) (b (L + 1)) σ s z.2))ᵀ * Uᵀ) z :=
    ((AMat.const U).mul (amat_cay _ analyticAt_snd).transpose).mul (AMat.const _)
  have hR : AMat (fun z : Point (nPar d (L + 1)) × (Fin r × Fin (b 0) → ℝ) =>
      V * cay (gen (b (L + 1)) (b 0) σ s z.2) * Vᵀ) z :=
    ((AMat.const V).mul (amat_cay _ analyticAt_snd)).mul (AMat.const _)
  refine analyticAt_vec fun i hi => ?_
  by_cases h : i = L
  · subst h
    simp only [rotA_last]
    exact hP.mul (hfst i)
  · simp only [rotA_of_ne _ _ _ h]
    cases i with
    | zero => simp only [hat_zero]; exact (hfst 0).mul hR
    | succ i => simp only [hat_succ]; exact hfst (i + 1)

/-! ### The slice equations -/

open Classical in
/-- The deviation of the rotated parameters from the slice. For pairs that are not tied it is the angle
itself, so that these angles are put to zero. -/
def slc (U : Matrix (Fin (d (L + 1))) (Fin r ⊕ Fin (b (L + 1))) ℝ) (V : Matrix (Fin (d 0)) (Fin r ⊕ Fin (b 0)) ℝ)
    (σ : Fin r → ℝ) (s : ℕ → ℝ) (z : Point (nPar d (L + 1)) × (Fin r × Fin (b 0) → ℝ)) (q : Fin r × Fin (b 0)) : ℝ :=
  if h : Tie (b (L + 1)) (b 0) σ s q.1 q.2.val then
    rotT σ s z.2 (tb U V z.1) (Sum.inr ⟨q.2.val, h.2.1⟩) (Sum.inl q.1) +
      rotT σ s z.2 (tb U V z.1) (Sum.inl q.1) (Sum.inr q.2)
  else z.2 q

theorem slc_tie {q : Fin r × Fin (b 0)} (h : Tie (b (L + 1)) (b 0) σ s q.1 q.2.val)
    (z : Point (nPar d (L + 1)) × (Fin r × Fin (b 0) → ℝ)) : slc U V σ s z q =
      rotT σ s z.2 (tb U V z.1) (Sum.inr ⟨q.2.val, h.2.1⟩) (Sum.inl q.1) +
        rotT σ s z.2 (tb U V z.1) (Sum.inl q.1) (Sum.inr q.2) := dite_eq_left h

theorem slc_not {q : Fin r × Fin (b 0)} (h : ¬ Tie (b (L + 1)) (b 0) σ s q.1 q.2.val)
    (z : Point (nPar d (L + 1)) × (Fin r × Fin (b 0) → ℝ)) : slc U V σ s z q = z.2 q := dite_eq_right h

theorem analyticAt_slc (z : Point (nPar d (L + 1)) × (Fin r × Fin (b 0) → ℝ)) :
    AnalyticAt ℝ (slc U V σ s) z := by
  have hT : AMat (fun z : Point (nPar d (L + 1)) × (Fin r × Fin (b 0) → ℝ) => rotT σ s z.2 (tb U V z.1)) z :=
    ((amat_cay _ analyticAt_snd).transpose.mul ((amat_tb z.1).comp (f := Prod.fst) analyticAt_fst)).mul
      (amat_cay _ analyticAt_snd)
  refine AnalyticAt.pi fun q => ?_
  by_cases h : Tie (b (L + 1)) (b 0) σ s q.1 q.2.val
  · simp only [slc_tie h]; exact (hT _ _).add (hT _ _)
  · simp only [slc_not h]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r × Fin (b 0) => ℝ) q).analyticAt _ |>.comp analyticAt_snd

variable {Wc : Point (nPar d (L + 1))}

theorem slc_zero (hc : tb U V Wc = blk₀ (b (L + 1)) (b 0) σ) : slc U V σ s (Wc, 0) = 0 := by
  funext q
  by_cases h : Tie (b (L + 1)) (b 0) σ s q.1 q.2.val
  · rw [slc_tie h]
    show rotT σ s 0 (tb U V Wc) _ _ + rotT σ s 0 (tb U V Wc) _ _ = 0
    rw [rotT_zero, hc]; exact add_zero 0
  · rw [slc_not h]

/-- The derivative in the angles is injective. -/
theorem slc_injective (hσ : ∀ i, 0 < σ i) (hc : tb U V Wc = blk₀ (b (L + 1)) (b 0) σ)
    (θ : Fin r × Fin (b 0) → ℝ) (h : fderiv ℝ (slc U V σ s) (Wc, 0) (0, θ) = 0) : θ = 0 := by
  have hd := (analyticAt_slc (U := U) (V := V) (σ := σ) (s := s) (Wc, 0)).differentiableAt
  have h1 : HasDerivAt (fun t : ℝ => slc U V σ s ((Wc, 0) + t • ((0 : Point (nPar d (L + 1))), θ)))
      (fun q => open Classical in if Tie (b (L + 1)) (b 0) σ s q.1 q.2.val then -(4 * σ q.1 * θ q) else θ q) 0 := by
    have e : ∀ t : ℝ, ((Wc, (0 : Fin r × Fin (b 0) → ℝ)) + t • ((0 : Point (nPar d (L + 1))), θ)) = (Wc, t • θ) := fun t => by
      rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add]
    simp only [e]
    refine hasDerivAt_pi.2 fun q => ?_
    by_cases ht : Tie (b (L + 1)) (b 0) σ s q.1 q.2.val
    · simp only [slc_tie ht, ite_eq_left ht, hc]
      exact rot_deriv θ ht
    · simp only [slc_not ht, ite_eq_right ht]
      simpa using (hasDerivAt_id (0:ℝ)).mul_const (θ q)
  rw [fderiv_line hd h1] at h
  funext q
  have h2 := congrFun h q
  by_cases ht : Tie (b (L + 1)) (b 0) σ s q.1 q.2.val
  · simp only [ite_eq_left ht, Pi.zero_apply] at h2
    have := hσ q.1
    have h3 : σ q.1 * θ q = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left this.ne'
  · simp only [ite_eq_right ht] at h2; exact h2

end LinearFlow
