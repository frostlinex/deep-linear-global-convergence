module

public import LinearFlow.Chart.Params

/-!
# The derivatives of the residual coordinates and of the fitted blocks

The residual factors can be changed one at a time without changing the fitted blocks `Π₁₁, Π₁₂, Π₂₁`, and
the fitted blocks can be varied freely. So the two sets of coordinates are independent.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient

noncomputable section
namespace LinearFlow

variable {d b : ℕ → ℕ} {L r : ℕ} {U : Matrix (Fin (d (L + 1))) (Fin r ⊕ Fin (b (L + 1))) ℝ}
  {V : Matrix (Fin (d 0)) (Fin r ⊕ Fin (b 0)) ℝ} {σ : Fin r → ℝ} {s : ℕ → ℝ}
  {E : ∀ i, Matrix (Fin (d i)) (Fin (b i)) ℝ} {D : ∀ i, Matrix (Fin (b i)) (Fin (d i)) ℝ}

/-- The moving frame at the parameters `W`. -/
def kw (U : Matrix (Fin (d (L + 1))) (Fin r ⊕ Fin (b (L + 1))) ℝ) (V : Matrix (Fin (d 0)) (Fin r ⊕ Fin (b 0)) ℝ)
    (W : Point (nPar d (L + 1))) : Matrix (Fin (d 0)) (Fin (d (L + 1))) ℝ := kfr U V (seg (fac W) 0 (L + 1))

/-- The residual coordinates `Z`. -/
def zmap (U : Matrix (Fin (d (L + 1))) (Fin r ⊕ Fin (b (L + 1))) ℝ) (V : Matrix (Fin (d 0)) (Fin r ⊕ Fin (b 0)) ℝ)
    (E : ∀ i, Matrix (Fin (d i)) (Fin (b i)) ℝ) (D : ∀ i, Matrix (Fin (b i)) (Fin (d i)) ℝ)
    (W : Point (nPar d (L + 1))) : Point (nPar b (L + 1)) := vec (L + 1) (zc (L + 1) E D (fac W) (kw U V W))

theorem tb_blocks (W : Point (nPar d (L + 1))) :
    (tb U V W).toBlocks₁₁ = U.toCols₁ᵀ * seg (fac W) 0 (L + 1) * V.toCols₁ ∧
    (tb U V W).toBlocks₁₂ = U.toCols₁ᵀ * seg (fac W) 0 (L + 1) * V.toCols₂ ∧
    (tb U V W).toBlocks₂₁ = U.toCols₂ᵀ * seg (fac W) 0 (L + 1) * V.toCols₁ ∧
    (tb U V W).toBlocks₂₂ = U.toCols₂ᵀ * seg (fac W) 0 (L + 1) * V.toCols₂ := by
  rw [tb, blocks_eq]
  exact ⟨Matrix.toBlocks_fromBlocks₁₁ _ _ _ _, Matrix.toBlocks_fromBlocks₁₂ _ _ _ _,
    Matrix.toBlocks_fromBlocks₂₁ _ _ _ _, Matrix.toBlocks_fromBlocks₂₂ _ _ _ _⟩

theorem pre_one (A : Chain d) (i : ℕ) : pre 1 A i = seg A 0 i := by rw [pre, Matrix.mul_one]

/-- The conditions under which the residual coordinates are defined. -/
structure ChartGood (U : Matrix (Fin (d (L + 1))) (Fin r ⊕ Fin (b (L + 1))) ℝ)
    (V : Matrix (Fin (d 0)) (Fin r ⊕ Fin (b 0)) ℝ) (E : ∀ i, Matrix (Fin (d i)) (Fin (b i)) ℝ)
    (D : ∀ i, Matrix (Fin (b i)) (Fin (d i)) ℝ) (W : Point (nPar d (L + 1))) : Prop where
  fit : (tb U V W).toBlocks₁₁.det ≠ 0
  gm : ∀ i ≤ L + 1, (gm (L + 1) E D (fac W) (kw U V W) i).det ≠ 0

theorem kw_mul_kw {W : Point (nPar d (L + 1))} (h : (tb U V W).toBlocks₁₁.det ≠ 0) :
    kw U V W * pre 1 (fac W) (L + 1) * kw U V W = kw U V W := by
  rw [pre_one]
  rw [(tb_blocks W).1] at h
  exact kap_mul_kap h

/-- The product of the residual factors, in the bases of (7.4): equation (8.3). -/
theorem seg_zmap (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hd : ∀ i ≤ L + 1, d i = r + b i)
    (hE0 : E 0 = V.toCols₂) (hEN : E (L + 1) = U.toCols₂) (hDN : D (L + 1) = U.toCols₂ᵀ)
    {W : Point (nPar d (L + 1))} (h : ChartGood U V E D W) :
    (tb U V W).toBlocks₂₂ = (tb U V W).toBlocks₂₁ * (tb U V W).toBlocks₁₁⁻¹ * (tb U V W).toBlocks₁₂ +
      seg (fac (zmap U V E D W)) 0 (L + 1) := by
  have hκ := kw_mul_kw h.fit
  have h11 := h.fit
  rw [(tb_blocks W).1] at h11
  have hinv : (U.toCols₁ᵀ * seg (fac W) 0 (L + 1) * V.toCols₁) * (U.toCols₁ᵀ * seg (fac W) 0 (L + 1) * V.toCols₁)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h11)
  have h1 : seg (fac (zmap U V E D W)) 0 (L + 1) = schur U V (seg (fac W) 0 (L + 1)) := by
    rw [zmap, seg_congr (fun _ _ hi => fac_vec _ hi) (Nat.zero_le _)]
    refine seg_zc_last (Nat.le_add_left 1 L) hU hV hE0 hEN hDN hκ fun i h1 h2 => ?_
    -- the idempotent has the form `1 - J K`
    let J := seg (fac W) 0 i * V.toCols₁ * (U.toCols₁ᵀ * seg (fac W) 0 (L + 1) * V.toCols₁)⁻¹
    let K := U.toCols₁ᵀ * suf (L + 1) (fac W) i
    have hprj : prj 1 (L + 1) (fac W) (kfr U V (seg (fac W) 0 (L + 1))) i = 1 - J * K := by
      rw [prj, pre_one, kfr, kap]; simp only [J, K, Matrix.mul_assoc]
    have hKJ : K * J = 1 := by
      calc K * J = U.toCols₁ᵀ * (suf (L + 1) (fac W) i * seg (fac W) 0 i) * V.toCols₁ *
            (U.toCols₁ᵀ * seg (fac W) 0 (L + 1) * V.toCols₁)⁻¹ := by simp only [J, K, Matrix.mul_assoc]
        _ = 1 := by rw [suf, ← seg_trans _ (Nat.zero_le i) h2.le, hinv]
    have hg := h.gm i h2.le
    rw [LinearFlow.gm, kw, hprj] at hg
    rw [LinearFlow.gm, hprj]
    exact proj_of_square (hd i h2.le) hKJ hg
  rw [h1, schur, (tb_blocks W).1, (tb_blocks W).2.1, (tb_blocks W).2.2.1, (tb_blocks W).2.2.2]
  abel

/-- At one point the constant matrices can be chosen such that `D i p(i) E i = 1`. -/
theorem exists_ED (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hd : ∀ i ≤ L + 1, d i = r + b i)
    {W : Point (nPar d (L + 1))} (h : (tb U V W).toBlocks₁₁.det ≠ 0) :
    ∃ (E : ∀ i, Matrix (Fin (d i)) (Fin (b i)) ℝ) (D : ∀ i, Matrix (Fin (b i)) (Fin (d i)) ℝ),
      E 0 = V.toCols₂ ∧ E (L + 1) = U.toCols₂ ∧ D (L + 1) = U.toCols₂ᵀ ∧
        ∀ i ≤ L + 1, gm (L + 1) E D (fac W) (kw U V W) i = 1 := by
  rw [(tb_blocks W).1] at h
  have hinv : (U.toCols₁ᵀ * seg (fac W) 0 (L + 1) * V.toCols₁) * (U.toCols₁ᵀ * seg (fac W) 0 (L + 1) * V.toCols₁)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h)
  have hex : ∀ i, ∃ (E : Matrix (Fin (d i)) (Fin (b i)) ℝ) (D : Matrix (Fin (b i)) (Fin (d i)) ℝ),
      i ≤ L + 1 → D * prj 1 (L + 1) (fac W) (kw U V W) i * E = 1 := by
    intro i
    by_cases hi : i ≤ L + 1
    · let J := seg (fac W) 0 i * V.toCols₁ * (U.toCols₁ᵀ * seg (fac W) 0 (L + 1) * V.toCols₁)⁻¹
      let K := U.toCols₁ᵀ * suf (L + 1) (fac W) i
      have hprj : prj 1 (L + 1) (fac W) (kw U V W) i = 1 - J * K := by
        rw [prj, pre_one, kw, kfr, kap]; simp only [J, K, Matrix.mul_assoc]
      have hKJ : K * J = 1 := by
        calc K * J = U.toCols₁ᵀ * (suf (L + 1) (fac W) i * seg (fac W) 0 i) * V.toCols₁ *
              (U.toCols₁ᵀ * seg (fac W) 0 (L + 1) * V.toCols₁)⁻¹ := by simp only [J, K, Matrix.mul_assoc]
          _ = 1 := by rw [suf, ← seg_trans _ (Nat.zero_le i) hi, hinv]
      obtain ⟨E, D, hED⟩ := exists_complement (hd i hi) hKJ
      exact ⟨E, D, fun _ => by rw [hprj]; exact hED⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose E' D' hED using hex
  have h0 : V.toCols₂ᵀ * prj 1 (L + 1) (fac W) (kw U V W) 0 * V.toCols₂ = 1 := by
    rw [prj, pre_one, seg_self, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, (orth_cols hV).2.2.2,
      ← Matrix.mul_assoc, kw, (kfr_mul hU hV _).2, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have h1 : U.toCols₂ᵀ * prj 1 (L + 1) (fac W) (kw U V W) (L + 1) * U.toCols₂ = 1 := by
    rw [prj, suf_self, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, (orth_cols hU).2.2.2,
      Matrix.mul_assoc, Matrix.mul_assoc (pre 1 (fac W) (L + 1)), kw, (kfr_mul hU hV _).1, Matrix.mul_zero,
      Matrix.mul_zero, sub_zero]
  refine ⟨Function.update (Function.update E' 0 V.toCols₂) (L + 1) U.toCols₂,
    Function.update (Function.update D' 0 V.toCols₂ᵀ) (L + 1) U.toCols₂ᵀ, ?_, Function.update_self .., Function.update_self .., fun i hi => ?_⟩
  · rw [Function.update_of_ne (Nat.succ_ne_zero L).symm, Function.update_self]
  · rw [gm]
    by_cases h2 : i = L + 1
    · subst h2; rw [Function.update_self, Function.update_self]; exact h1
    · rw [Function.update_of_ne h2, Function.update_of_ne h2]
      by_cases h3 : i = 0
      · subst h3; rw [Function.update_self, Function.update_self]; exact h0
      · rw [Function.update_of_ne h3, Function.update_of_ne h3]; exact hED i hi

/-! ### Analyticity -/

theorem amat_kw {W : Point (nPar d (L + 1))} (h : (tb U V W).toBlocks₁₁.det ≠ 0) : AMat (kw U V) W := by
  rw [(tb_blocks W).1] at h
  exact ((AMat.const _).mul (AMat.inv (((AMat.const _).mul (amat_seg 0 (L + 1) W)).mul (AMat.const _)) h)).mul
    (AMat.const _)

theorem amat_prj {W : Point (nPar d (L + 1))} (h : (tb U V W).toBlocks₁₁.det ≠ 0) (i : ℕ) :
    AMat (fun W => prj 1 (L + 1) (fac W) (kw U V W) i) W :=
  (AMat.const 1).sub ((((amat_seg 0 i W).mul (AMat.const 1)).mul (amat_kw h)).mul (amat_seg i (L + 1) W))

theorem amat_gm {W : Point (nPar d (L + 1))} (h : (tb U V W).toBlocks₁₁.det ≠ 0) (i : ℕ) :
    AMat (fun W => gm (L + 1) E D (fac W) (kw U V W) i) W :=
  ((AMat.const _).mul (amat_prj h i)).mul (AMat.const _)

theorem analyticAt_zmap {W : Point (nPar d (L + 1))} (h : ChartGood U V E D W) : AnalyticAt ℝ (zmap U V E D) W := by
  refine analyticAt_vec fun i hi => ?_
  exact (AMat.inv (amat_gm h.fit (i + 1)) (h.gm (i + 1) hi)).mul
    ((((AMat.const _).mul (amat_prj h.fit (i + 1))).mul (amat_fac i W)).mul (amat_prj h.fit i) |>.mul (AMat.const _))

/-- The conditions hold near a point where they hold. -/
theorem ChartGood.eventually {W : Point (nPar d (L + 1))} (h : ChartGood U V E D W) : ∀ᶠ W' in 𝓝 W, ChartGood U V E D W' := by
  have h1 : ∀ᶠ W' in 𝓝 W, (tb U V W').toBlocks₁₁.det ≠ 0 := by
    have : AMat (fun W' => (tb U V W').toBlocks₁₁) W := fun i j => amat_tb W (Sum.inl i) (Sum.inl j)
    exact this.det.continuousAt.eventually_ne h.fit
  have h2 : ∀ᶠ W' in 𝓝 W, ∀ i ∈ Finset.range (L + 2), (LinearFlow.gm (L + 1) E D (fac W') (kw U V W') i).det ≠ 0 := by
    refine (Finset.eventually_all _).2 fun i hi => ?_
    exact (amat_gm h.fit i).det.continuousAt.eventually_ne (h.gm i (by have := Finset.mem_range.1 hi; omega))
  filter_upwards [h1, h2] with W' h3 h4
  exact ⟨h3, fun i hi => h4 i (Finset.mem_range.2 (by omega))⟩

end LinearFlow
