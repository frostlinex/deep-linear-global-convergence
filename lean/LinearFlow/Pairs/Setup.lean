module

public import LinearFlow.Flow.Spectral
public import LinearFlow.Pairs.MeanValue

/-!
# Section 5.2: the coordinates `y`, `w`, the set `𝒢`, and Lemma 5.1

The parameter is `e = (q, μ)`. The divisors `μ_1, …, μ_m` are the first `m` entries of a
vector in `ℝⁿ`; the remaining entries are not used.
-/

@[expose] public section


open Set Filter Topology WithLp MeasureTheory
open DefinableGradient
open scoped RealInnerProductSpace NNReal

noncomputable section
namespace LinearFlow

variable {n : ℕ}

/-! ### Linear maps attached to a block structure -/

/-- `y ↦ U_0 y_0` as a linear map. -/
def zeroPartL (blk : Fin n → ℕ) (U : Fin n → Point n) : Point n →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap
    { toFun := zeroPart blk U
      map_add' := fun y z => by
        simp only [zeroPart, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp [add_smul]
      map_smul' := fun c y => by
        simp only [zeroPart, Finset.smul_sum]
        exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp [mul_smul] }

@[simp] theorem zeroPartL_apply (blk : Fin n → ℕ) (U : Fin n → Point n) (y : Point n) :
    zeroPartL blk U y = zeroPart blk U y := rfl

/-- Projection on a set of coordinates. -/
def coordProj (I : Set (Fin n)) : Point n →L[ℝ] Point n :=
  open Classical in
  LinearMap.toContinuousLinearMap
    { toFun := fun y => toLp 2 fun a => if a ∈ I then y a else 0
      map_add' := fun y z => by ext a; by_cases h : a ∈ I <;> simp [h]
      map_smul' := fun c y => by ext a; by_cases h : a ∈ I <;> simp [h] }

theorem coordProj_apply (I : Set (Fin n)) [DecidablePred (· ∈ I)] (y : Point n) (a : Fin n) :
    coordProj I y a = if a ∈ I then y a else 0 := by
  simp only [coordProj, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

theorem norm_coordProj_le (I : Set (Fin n)) (y : Point n) : ‖coordProj I y‖ ≤ ‖y‖ := by
  classical
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun a _ => ?_
  rw [coordProj_apply]
  split_ifs
  · exact le_rfl
  · simp [sq_nonneg]

theorem blockPart_eq (blk : Fin n → ℕ) (i : ℕ) (y : Point n) :
    blockPart blk i y = coordProj {a | blk a = i} y := by
  classical
  ext a
  rw [blockPart_apply, coordProj_apply]
  rfl

/-- `y ↦ (A_i y_i)_i` as a linear map. -/
def diagMulL (A : Fin n → ℝ) : Point n →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap
    { toFun := diagMul A
      map_add' := fun y z => by ext a; simp [diagMul, mul_add]
      map_smul' := fun c y => by ext a; simp [diagMul, mul_left_comm] }

@[simp] theorem diagMulL_apply (A : Fin n → ℝ) (y : Point n) : diagMulL A y = diagMul A y := rfl

theorem norm_diagMul_le {A : Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M) (hA : ∀ a, |A a| ≤ M) (y : Point n) :
    ‖diagMul A y‖ ≤ M * ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  show ‖A a * y a‖ ^ 2 ≤ _
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hA a) 2) (sq_nonneg _)

/-- `|U_0 y_0| ≤ |y|` for an orthonormal frame. -/
theorem norm_zeroPart_le {blk : Fin n → ℕ} {U : Fin n → Point n} (hU : Orthonormal ℝ U)
    (y : Point n) : ‖zeroPart blk U y‖ ≤ ‖y‖ := by
  classical
  have h1 : zeroPart blk U y = ∑ a, (coordProj {a | blk a = 0} y a) • U a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coordProj_apply]
    by_cases h : blk a = 0 <;> simp [h]
  have h2 : ∀ b, ⟪U b, zeroPart blk U y⟫ = coordProj {a | blk a = 0} y b := fun b => by
    rw [h1, inner_sum, Finset.sum_eq_single b]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, hU.1 b]; simp
    · intro a _ ha
      rw [inner_smul_right, hU.2 (Ne.symm ha), mul_zero]
    · simp
  have h3 : ‖zeroPart blk U y‖ ^ 2 = ‖coordProj {a | blk a = 0} y‖ ^ 2 := by
    rw [frame_norm_sq hU, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun b _ => by rw [h2, Real.norm_eq_abs, sq_abs]
  have h4 : ‖zeroPart blk U y‖ = ‖coordProj {a | blk a = 0} y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (zeroPart blk U y)), h3, Real.sqrt_sq (norm_nonneg _)]
  rw [h4]
  exact norm_coordProj_le _ y

/-! ### The coordinates and the set `𝒢` -/

/-- Extend `(μ_1,…,μ_n)` to all indices. -/
def extD (v : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then v ⟨i, h⟩ else 1

/-- The data that determine `𝒢`: the pattern, the frame and diagonal entries, and the
numbers `η` and `B` of items (1), (6), (7) in Section 5.1. -/
structure FrameData (n : ℕ) where
  m : ℕ
  blk : Fin n → ℕ
  c : ℕ → Fin n
  U : Fin n → Point n
  A : Fin n → ℝ
  η : ℝ
  Bd : ℝ

variable (F : Point n → ℝ) (D : FrameData n)

/-- The scales at the state `(q,x)`. -/
def FrameData.sc (x : Point n) (q : ℝ) (i : ℕ) : ℝ := scaleOf F D.c i (x, q)

/-- `y(q,μ,x)`, equation (4.5). -/
def yval (e : ℝ × (Fin n → ℝ)) (x : Point n) : Point n :=
  toLp 2 fun a => ⟪D.U a, jet F (D.blk a) (x, e.1)⟫ / divs (extD e.2) (D.blk a)

/-- `w(q,μ,x)`, equation (4.5). -/
def wval (e : ℝ × (Fin n → ℝ)) (x : Point n) : Point n :=
  toLp 2 fun a => ⟪D.U a, jet F (D.blk a + 1) (x, e.1)⟫ / divs (extD e.2) (D.blk a)

/-- The derivatives `y[ξ]` and `w[ξ]` in a direction, with `q` and `μ` fixed. -/
def yder (e : ℝ × (Fin n → ℝ)) (x ξ : Point n) : Point n :=
  yv D.blk (fun j => spaceDeriv F j (x, e.1)) (extD e.2) D.U ξ

def wder (e : ℝ × (Fin n → ℝ)) (x ξ : Point n) : Point n :=
  wv D.blk (fun j => spaceDeriv F j (x, e.1)) (extD e.2) D.U ξ

/-- The set `𝒢` of Section 5.2: `(q,μ,x) ∈ 𝒢`. -/
def InG (B : Set (Point n)) (e : ℝ × (Fin n → ℝ)) (x : Point n) : Prop :=
  x ∈ B ∧ Admissible D.m (D.sc F x e.1) (extD e.2) ∧
    (∀ i, 1 ≤ i → i ≤ D.m → D.Bd ≤ D.sc F x e.1 i) ∧
    ∀ ξ, DiffEst D.η D.m D.blk (D.sc F x e.1) D.A D.U ξ (yder F D e x ξ) (wder F D e x ξ)

/-- The conclusion of Lemma 5.1 for the differences of two states. -/
structure PairEst (ε : ℝ) (Δx Δy Δw : Point n) : Prop where
  space : ‖Δx - zeroPart D.blk D.U Δy‖ ≤ 2 * D.η * ‖Δy‖
  size : ‖Δx‖ ≤ 2 * ‖Δy‖
  block : ∃ ab : ℕ → ℝ, ab 0 = 1 ∧ (∀ i, 1 ≤ i → i ≤ D.m → D.Bd ≤ ab i) ∧
    ∀ i ≤ D.m, ‖blockPart D.blk i (Δw - ab i • diagMul D.A Δy)‖ ≤ ε / 2 * ab i * ‖Δy‖

variable {F D}

section deriv
variable {O : Set (Point n)}

theorem hasFDerivAt_jet_space (hF : AnalyticOnNhd ℝ F O) (j : ℕ) {x : Point n} (hx : x ∈ O) (q : ℝ) :
    HasFDerivAt (fun x => jet F j (x, q)) (spaceDeriv F j (x, q)) x := by
  have h1 : HasFDerivAt (jet F j) (fderiv ℝ (jet F j) (x, q)) (x, q) :=
    (analytic_jet hF j (x, q) ⟨hx, mem_univ _⟩).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun x : Point n => (x, q)) (ContinuousLinearMap.inl ℝ (Point n) ℝ) x :=
    hasFDerivAt_prodMk_left x q
  exact h1.comp x h2

theorem hasDerivWithinAt_pair (hF : AnalyticOnNhd ℝ F O) (j : ℕ) (u : Point n) (α : ℝ)
    {p : ℝ → Point n} {ξ : Point n} {s : Set ℝ} {τ : ℝ} (hx : p τ ∈ O) (q : ℝ)
    (hp : HasDerivWithinAt p ξ s τ) :
    HasDerivWithinAt (fun τ => ⟪u, jet F j (p τ, q)⟫ / α) (⟪u, spaceDeriv F j (p τ, q) ξ⟫ / α) s τ := by
  have h1 := (hasFDerivAt_jet_space hF j hx q).comp_hasDerivWithinAt τ hp
  have h2 := ((innerSL ℝ u).hasFDerivAt (x := jet F j (p τ, q))).comp_hasDerivWithinAt τ h1
  exact h2.div_const α

/-- Chain rule: `∂_τ y = y[∂_τ x]`. -/
theorem hasDerivWithinAt_yval (hF : AnalyticOnNhd ℝ F O) (e : ℝ × (Fin n → ℝ))
    {p : ℝ → Point n} {ξ : Point n} {s : Set ℝ} {τ : ℝ} (hx : p τ ∈ O)
    (hp : HasDerivWithinAt p ξ s τ) :
    HasDerivWithinAt (fun τ => yval F D e (p τ)) (yder F D e (p τ) ξ) s τ := by
  have h1 : HasDerivWithinAt (fun τ => (yval F D e (p τ)).ofLp) (yder F D e (p τ) ξ).ofLp s τ :=
    hasDerivWithinAt_pi.2 fun a => hasDerivWithinAt_pair hF _ _ _ hx _ hp
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.hasFDerivAt
    ).comp_hasDerivWithinAt τ h1

/-- Chain rule: `∂_τ w = w[∂_τ x]`. -/
theorem hasDerivWithinAt_wval (hF : AnalyticOnNhd ℝ F O) (e : ℝ × (Fin n → ℝ))
    {p : ℝ → Point n} {ξ : Point n} {s : Set ℝ} {τ : ℝ} (hx : p τ ∈ O)
    (hp : HasDerivWithinAt p ξ s τ) :
    HasDerivWithinAt (fun τ => wval F D e (p τ)) (wder F D e (p τ) ξ) s τ := by
  have h1 : HasDerivWithinAt (fun τ => (wval F D e (p τ)).ofLp) (wder F D e (p τ) ξ).ofLp s τ :=
    hasDerivWithinAt_pi.2 fun a => hasDerivWithinAt_pair hF _ _ _ hx _ hp
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.hasFDerivAt
    ).comp_hasDerivWithinAt τ h1

/-- `w` is Lipschitz along a Lipschitz path. -/
theorem wval_lipschitz (hF : AnalyticOnNhd ℝ F O) (e : ℝ × (Fin n → ℝ)) {p : ℝ → Point n}
    {K : ℝ≥0} (hp : LipschitzOnWith K p (Icc 0 1)) (hpO : ∀ τ ∈ Icc (0:ℝ) 1, p τ ∈ O) :
    ∃ K', LipschitzOnWith K' (fun τ => wval F D e (p τ)) (Icc 0 1) := by
  have h1 : LocallyLipschitzOn (Icc (0:ℝ) 1) fun τ => wval F D e (p τ) := by
    intro τ hτ
    have hC1 : ContDiffAt ℝ 1 (fun x => wval F D e x) (p τ) := by
      refine contDiffAt_euclidean.2 fun a => ?_
      have h2 : ContDiffAt ℝ 1 (fun x => jet F (D.blk a + 1) (x, e.1)) (p τ) := by
        have h3 : ContDiffAt ℝ 1 (jet F (D.blk a + 1)) (p τ, e.1) :=
          (analytic_jet hF _ (p τ, e.1) ⟨hpO τ hτ, mem_univ _⟩).contDiffAt
        exact h3.comp (p τ) (contDiffAt_id.prodMk contDiffAt_const)
      exact (contDiffAt_const.inner ℝ h2).div_const _
    obtain ⟨K₁, t, ht, hK₁⟩ := hC1.exists_lipschitzOnWith
    refine ⟨K₁ * K, p ⁻¹' t ∩ Icc 0 1, ?_, ?_⟩
    · exact inter_mem ((hp.continuousOn τ hτ) ht) self_mem_nhdsWithin
    · exact hK₁.comp (hp.mono inter_subset_right) fun a ha => ha.1
  exact h1.exists_lipschitzOnWith_of_compact isCompact_Icc

end deriv

/-- **Lemma 5.1.** A path as in Lemma 3.1 inside `𝒢`, with `y = y(q,μ,x)` along the path,
gives the estimates (5.1) and (5.2) for the differences of its end points. -/
theorem pair_estimate {O B : Set (Point n)} (hF : AnalyticOnNhd ℝ F O) (hBO : B ⊆ O)
    (hU : Orthonormal ℝ D.U) {δ g ε : ℝ} (hη0 : 0 ≤ D.η) (hη : D.η ≤ 1 / 10) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 10) (hg : 0 < g) (hA : ∀ a, |D.A a| ≤ 1 / g)
    (hsmall : D.η * (1 + 3 * δ) + 3 * δ / g ≤ ε / 2)
    {e : ℝ × (Fin n → ℝ)} {x₀ x₁ : Point n} {px py : ℝ → Point n} {K : ℝ≥0}
    (hpx : LipschitzOnWith K px (Icc 0 1)) (hpy : LipschitzOnWith K py (Icc 0 1))
    (hx0 : px 0 = x₀) (hx1 : px 1 = x₁)
    (hG : ∀ τ ∈ Icc (0:ℝ) 1, InG F D B e (px τ) ∧ py τ = yval F D e (px τ))
    (hder : ∀ᵐ τ : ℝ, τ ∈ Icc (0:ℝ) 1 → ∃ vx vy, HasDerivAt px vx τ ∧ HasDerivAt py vy τ ∧
      ‖vx - (x₁ - x₀)‖ ≤ δ * (‖x₁ - x₀‖ + ‖yval F D e x₁ - yval F D e x₀‖) ∧
      ‖vy - (yval F D e x₁ - yval F D e x₀)‖ ≤
        δ * (‖x₁ - x₀‖ + ‖yval F D e x₁ - yval F D e x₀‖)) :
    PairEst D ε (x₁ - x₀) (yval F D e x₁ - yval F D e x₀) (wval F D e x₁ - wval F D e x₀) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hy0 : py 0 = yval F D e x₀ := by rw [(hG 0 h0).2, hx0]
  have hy1 : py 1 = yval F D e x₁ := by rw [(hG 1 h1).2, hx1]
  set Δx := x₁ - x₀ with hΔx
  set Δy := yval F D e x₁ - yval F D e x₀ with hΔy
  set N := ‖Δx‖ + ‖Δy‖ with hN
  have hpO : ∀ τ ∈ Icc (0:ℝ) 1, px τ ∈ O := fun τ hτ => hBO (hG τ hτ).1.1
  -- the derivative of `y` along the path is `y[∂x]`
  have hchain : ∀ᵐ τ : ℝ, τ ∈ Icc (0:ℝ) 1 → ∃ vx vy, HasDerivAt px vx τ ∧ HasDerivAt py vy τ ∧
      vy = yder F D e (px τ) vx ∧ ‖vx - Δx‖ ≤ δ * N ∧ ‖vy - Δy‖ ≤ δ * N := by
    filter_upwards [hder] with τ hτ hmem
    obtain ⟨vx, vy, hvx, hvy, hbx, hby⟩ := hτ hmem
    refine ⟨vx, vy, hvx, hvy, ?_, hbx, hby⟩
    have h2 := hasDerivWithinAt_yval (D := D) hF e (hpO τ hmem) (hvx.hasDerivWithinAt (s := Icc 0 1))
    have h3 : HasDerivWithinAt py (yder F D e (px τ) vx) (Icc 0 1) τ :=
      h2.congr (fun r hr => (hG r hr).2) (hG τ hmem).2
    exact (uniqueDiffOn_Icc zero_lt_one τ hmem).eq_deriv _ hvy.hasDerivWithinAt h3
  have hvybound : ∀ vy : Point n, ‖vy - Δy‖ ≤ δ * N → ‖vy‖ ≤ ‖Δy‖ + δ * N := fun vy h => by
    have := norm_add_le (vy - Δy) Δy
    rw [sub_add_cancel] at this
    linarith
  -- first estimate
  have hsp : ‖Δx - zeroPart D.blk D.U Δy‖ ≤ D.η * (‖Δy‖ + δ * N) := by
    have hlip : LipschitzOnWith (K + ‖zeroPartL D.blk D.U‖₊ * K)
        (fun τ => px τ - zeroPartL D.blk D.U (py τ)) (Icc 0 1) :=
      hpx.sub ((zeroPartL D.blk D.U).lipschitzWith.comp_lipschitzOnWith hpy)
    have h2 := norm_sub_weighted_le hlip (ψ := fun _ => 0) (φ := fun _ => D.η * (‖Δy‖ + δ * N))
      continuousOn_const continuousOn_const (0 : Point n) (by
        filter_upwards [hchain] with τ hτ hmem
        obtain ⟨vx, vy, hvx, hvy, hch, -, hby⟩ := hτ hmem
        refine ⟨_, (hvx.sub ((zeroPartL D.blk D.U).hasFDerivAt.comp_hasDerivAt τ hvy)).hasDerivWithinAt, ?_⟩
        have h3 := ((hG τ hmem).1.2.2.2 vx).space
        rw [← hch] at h3
        rw [zero_smul, sub_zero, zeroPartL_apply]
        exact h3.trans (mul_le_mul_of_nonneg_left (hvybound vy hby) hη0))
    have h4 : px 1 - zeroPartL D.blk D.U (py 1) - (px 0 - zeroPartL D.blk D.U (py 0)) =
        Δx - zeroPart D.blk D.U Δy := by
      rw [hx0, hx1, hy0, hy1, ← zeroPartL_apply, hΔx, hΔy, map_sub]; abel
    rw [h4] at h2
    simpa using h2
  have hsize : ‖Δx‖ ≤ 2 * ‖Δy‖ := by
    have h2 : ‖Δx‖ ≤ ‖Δx - zeroPart D.blk D.U Δy‖ + ‖zeroPart D.blk D.U Δy‖ := by
      have := norm_add_le (Δx - zeroPart D.blk D.U Δy) (zeroPart D.blk D.U Δy)
      rwa [sub_add_cancel] at this
    have h3 := norm_zeroPart_le (blk := D.blk) hU Δy
    have h4 : D.η * (‖Δy‖ + δ * N) ≤ 1 / 10 * (‖Δy‖ + 1 / 10 * N) := by
      have : 0 ≤ N := by positivity
      have h5 : ‖Δy‖ + δ * N ≤ ‖Δy‖ + 1 / 10 * N := by nlinarith
      exact mul_le_mul hη h5 (by positivity) (by norm_num)
    have := norm_nonneg Δx
    have := norm_nonneg Δy
    rw [hN] at h4
    nlinarith
  have hN3 : N ≤ 3 * ‖Δy‖ := by rw [hN]; linarith
  have hyb : ‖Δy‖ + δ * N ≤ (1 + 3 * δ) * ‖Δy‖ := by nlinarith
  refine ⟨?_, hsize, ?_⟩
  · refine hsp.trans ?_
    have h2 : ‖Δy‖ + δ * N ≤ 2 * ‖Δy‖ := by nlinarith [norm_nonneg Δy]
    calc D.η * (‖Δy‖ + δ * N) ≤ D.η * (2 * ‖Δy‖) := mul_le_mul_of_nonneg_left h2 hη0
      _ = _ := by ring
  · -- second estimate, with the averages of the scales along the path
    let ψ : ℕ → ℝ → ℝ := fun i τ => D.sc F (px τ) e.1 i
    have hψc : ∀ i, ContinuousOn (ψ i) (Icc 0 1) := fun i => by
      have h2 := continuousOn_scaleOf hF D.c i
      exact h2.comp (hpx.continuousOn.prodMk continuousOn_const) fun τ hτ => ⟨hpO τ hτ, mem_univ _⟩
    have hψ0 : ∀ i τ, 0 ≤ ψ i τ := fun i τ => scaleOf_nonneg F D.c i _
    have hu : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
    have hψi : ∀ i, IntervalIntegrable (ψ i) volume 0 1 := fun i =>
      ContinuousOn.intervalIntegrable (by rw [hu]; exact hψc i)
    refine ⟨fun i => ∫ τ in (0:ℝ)..1, ψ i τ, ?_, fun i hi1 him => ?_, fun i him => ?_⟩
    · have : ψ 0 = fun _ => (1:ℝ) := by funext τ; exact scaleOf_zero F D.c _
      simp [this]
    · have h2 : ∫ _τ in (0:ℝ)..1, D.Bd ≤ ∫ τ in (0:ℝ)..1, ψ i τ :=
        intervalIntegral.integral_mono_on zero_le_one (by simp) (hψi i)
          fun τ hτ => (hG τ hτ).1.2.2.1 i hi1 him
      simpa using h2
    · obtain ⟨K', hK'⟩ := wval_lipschitz (D := D) hF e hpx hpO
      let Pi := coordProj {a | D.blk a = i}
      have h2 := norm_sub_weighted_le (Pi.lipschitzWith.comp_lipschitzOnWith hK') (hψc i)
        (φ := fun τ => ψ i τ * (ε / 2 * ‖Δy‖)) ((hψc i).mul continuousOn_const)
        (Pi (diagMul D.A Δy)) (by
          filter_upwards [hchain] with τ hτ hmem
          obtain ⟨vx, vy, hvx, hvy, hch, -, hby⟩ := hτ hmem
          refine ⟨_, Pi.hasFDerivAt.comp_hasDerivWithinAt τ
            (hasDerivWithinAt_wval hF e (hpO τ hmem) hvx.hasDerivWithinAt), ?_⟩
          have h3 := ((hG τ hmem).1.2.2.2 vx).block i him
          rw [← hch, blockPart_eq] at h3
          have h4 : Pi (wder F D e (px τ) vx) - ψ i τ • Pi (diagMul D.A Δy) =
              Pi (wder F D e (px τ) vx - ψ i τ • diagMul D.A vy) +
                ψ i τ • Pi (diagMul D.A (vy - Δy)) := by
            have h5 : diagMul D.A (vy - Δy) = diagMul D.A vy - diagMul D.A Δy := by
              rw [← diagMulL_apply, map_sub]; rfl
            rw [h5, map_sub, map_sub, map_smul]
            module
          rw [h4]
          refine (norm_add_le _ _).trans ?_
          have h6 : ‖ψ i τ • Pi (diagMul D.A (vy - Δy))‖ ≤ ψ i τ * (1 / g * (δ * N)) := by
            rw [norm_smul, Real.norm_of_nonneg (hψ0 i τ)]
            refine mul_le_mul_of_nonneg_left ?_ (hψ0 i τ)
            refine (norm_coordProj_le _ _).trans ((norm_diagMul_le (by positivity) hA _).trans ?_)
            exact mul_le_mul_of_nonneg_left hby (by positivity)
          have h7 : D.η * ψ i τ * ‖vy‖ ≤ D.η * ψ i τ * ((1 + 3 * δ) * ‖Δy‖) :=
            mul_le_mul_of_nonneg_left ((hvybound vy hby).trans hyb) (mul_nonneg hη0 (hψ0 i τ))
          have h8 : 1 / g * (δ * N) ≤ 3 * δ / g * ‖Δy‖ := by
            have : δ * N ≤ δ * (3 * ‖Δy‖) := mul_le_mul_of_nonneg_left hN3 hδ0
            calc 1 / g * (δ * N) ≤ 1 / g * (δ * (3 * ‖Δy‖)) :=
                  mul_le_mul_of_nonneg_left this (by positivity)
              _ = _ := by ring
          calc ‖Pi (wder F D e (px τ) vx - ψ i τ • diagMul D.A vy)‖ +
                ‖ψ i τ • Pi (diagMul D.A (vy - Δy))‖
              ≤ D.η * ψ i τ * ((1 + 3 * δ) * ‖Δy‖) + ψ i τ * (3 * δ / g * ‖Δy‖) :=
                add_le_add (h3.trans h7) (h6.trans (mul_le_mul_of_nonneg_left h8 (hψ0 i τ)))
            _ = ψ i τ * ((D.η * (1 + 3 * δ) + 3 * δ / g) * ‖Δy‖) := by ring
            _ ≤ ψ i τ * (ε / 2 * ‖Δy‖) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)) (hψ0 i τ))
      rw [blockPart_eq]
      have h3 : Pi (wval F D e x₁ - wval F D e x₀ - (∫ τ in (0:ℝ)..1, ψ i τ) • diagMul D.A Δy) =
          (Pi ∘ fun τ => wval F D e (px τ)) 1 - (Pi ∘ fun τ => wval F D e (px τ)) 0 -
            (∫ τ in (0:ℝ)..1, ψ i τ) • Pi (diagMul D.A Δy) := by
        simp only [Function.comp_apply, hx0, hx1, map_sub, map_smul]
      rw [h3]
      refine h2.trans (le_of_eq ?_)
      rw [intervalIntegral.integral_mul_const]
      ring

end LinearFlow
