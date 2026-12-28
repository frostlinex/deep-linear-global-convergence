module

public import LinearFlow.Chart.Implicit
public import LinearFlow.Chart.Coordinates
public import LinearFlow.Network.Bounded

/-!
# Rotations for tied singular values

If a missed singular value `s j` equals a fitted one `σ i`, the loss is invariant under simultaneous
rotations of the `i`-th and `(r+j)`-th basis vectors at both ends of the network. The proof of Lemma 8.1
uses these rotations to split off the directions in which the quadratic part of the loss is degenerate.
Here the rotations are Cayley transforms of the generators.
-/

@[expose] public section


open Matrix Set Filter Topology
open DefinableGradient

noncomputable section
namespace LinearFlow

variable {r bo bi : ℕ} {σ : Fin r → ℝ} {s : ℕ → ℝ}

/-- The pair `(i, j)` is a tie. -/
def Tie (bo bi : ℕ) (σ : Fin r → ℝ) (s : ℕ → ℝ) (i : Fin r) (j : ℕ) : Prop := j < bi ∧ j < bo ∧ s j = σ i

open Classical in
/-- The angle for the pair `(i, j)`. It is zero if there is no tie. -/
def ang (bo : ℕ) (σ : Fin r → ℝ) (s : ℕ → ℝ) (θ : Fin r × Fin bi → ℝ) (i : Fin r) (j : ℕ) : ℝ :=
  if h : Tie bo bi σ s i j then θ (i, ⟨j, h.1⟩) else 0

theorem ang_of_tie {θ : Fin r × Fin bi → ℝ} {i : Fin r} {j : ℕ} (h : Tie bo bi σ s i j) :
    ang bo σ s θ i j = θ (i, ⟨j, h.1⟩) := dite_eq_left h

theorem ang_eq_zero {θ : Fin r × Fin bi → ℝ} {i : Fin r} {j : ℕ} (h : ¬ Tie bo bi σ s i j) :
    ang bo σ s θ i j = 0 := dite_eq_right h

theorem ang_mul (θ : Fin r × Fin bi → ℝ) (i : Fin r) (j : ℕ) : ang bo σ s θ i j * s j = σ i * ang bo σ s θ i j := by
  by_cases h : Tie bo bi σ s i j
  · rw [h.2.2]; ring
  · rw [ang_eq_zero h]; ring

/-- The skew generator on the side with `c` complementary directions. -/
def gen (bo c : ℕ) (σ : Fin r → ℝ) (s : ℕ → ℝ) (θ : Fin r × Fin bi → ℝ) : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) ℝ :=
  Matrix.fromBlocks 0 (-(Matrix.of fun i j => ang bo σ s θ i j.val)) (Matrix.of fun i j => ang bo σ s θ i j.val)ᵀ 0

theorem gen_skew (c : ℕ) (θ : Fin r × Fin bi → ℝ) : (gen bo c σ s θ)ᵀ = -gen bo c σ s θ := by
  rw [gen, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp only [Matrix.transpose_zero, Matrix.transpose_neg, Matrix.transpose_transpose, neg_zero, neg_neg]

theorem gen_smul (c : ℕ) (t : ℝ) (θ : Fin r × Fin bi → ℝ) : gen bo c σ s (t • θ) = t • gen bo c σ s θ := by
  have h : ∀ i j, ang bo σ s (t • θ) i j = t * ang bo σ s θ i j := fun i j => by
    by_cases h : Tie bo bi σ s i j
    · rw [ang_of_tie h, ang_of_tie h]; rfl
    · rw [ang_eq_zero h, ang_eq_zero h, mul_zero]
  ext (i | i) (j | j) <;> simp [gen, h]

theorem gen_zero (c : ℕ) : gen bo c σ s (0 : Fin r × Fin bi → ℝ) = 0 := by
  have := gen_smul (bo := bo) (σ := σ) (s := s) c 0 (0 : Fin r × Fin bi → ℝ)
  rwa [zero_smul, zero_smul] at this

/-- The matrix `M` of (7.4) in the bases of (7.4). -/
def blk (bo bi : ℕ) (σ : Fin r → ℝ) (s : ℕ → ℝ) : Matrix (Fin r ⊕ Fin bo) (Fin r ⊕ Fin bi) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal σ) 0 0 (rdiag bo bi s)

/-- The critical product in the bases of (7.4). -/
def blk₀ (bo bi : ℕ) (σ : Fin r → ℝ) : Matrix (Fin r ⊕ Fin bo) (Fin r ⊕ Fin bi) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal σ) 0 0 0

/-- The generators intertwine `M`. -/
theorem gen_mul_blk (θ : Fin r × Fin bi → ℝ) :
    gen bo bo σ s θ * blk bo bi σ s = blk bo bi σ s * gen bo bi σ s θ := by
  rw [gen, gen, blk, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg]
  congr 1
  · congr 1
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply, Matrix.of_apply, ← ang_mul]
    simp only [Matrix.of_apply, rdiag]
    by_cases hj : j.val < bo
    · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
      · simp
      · intro l _ hl
        have : l.val ≠ j.val := fun h => hl (Fin.ext h)
        simp [this]
      · simp
    · rw [ang_eq_zero (fun h => hj h.2.1), zero_mul]
      refine Finset.sum_eq_zero fun l _ => ?_
      have : l.val ≠ j.val := fun h => hj (h ▸ l.2)
      simp [this]
  · ext l i
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_comm, ← ang_mul]
    simp only [Matrix.of_apply, rdiag, Matrix.transpose_apply]
    by_cases hl : l.val < bi
    · rw [Finset.sum_eq_single ⟨l.val, hl⟩]
      · simp; ring
      · intro j _ hj
        have : l.val ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [this]
      · simp
    · rw [ang_eq_zero (fun h => hl h.1), zero_mul]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      have : l.val ≠ j.val := fun h => hl (h ▸ j.2)
      simp [this]
  · exact neg_zero.symm

/-- The rotated product, in the bases of (7.4). -/
def rotT (σ : Fin r → ℝ) (s : ℕ → ℝ) (θ : Fin r × Fin bi → ℝ) (T : Matrix (Fin r ⊕ Fin bo) (Fin r ⊕ Fin bi) ℝ) :
    Matrix (Fin r ⊕ Fin bo) (Fin r ⊕ Fin bi) ℝ := (cay (gen bo bo σ s θ))ᵀ * T * cay (gen bo bi σ s θ)

theorem rotT_zero (T : Matrix (Fin r ⊕ Fin bo) (Fin r ⊕ Fin bi) ℝ) : rotT σ s 0 T = T := by
  rw [rotT, gen_zero, gen_zero, cay_zero, cay_zero, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Rotations preserve the distance to `M`. -/
theorem ip_rotT (θ : Fin r × Fin bi → ℝ) (T : Matrix (Fin r ⊕ Fin bo) (Fin r ⊕ Fin bi) ℝ) :
    ip (rotT σ s θ T - blk bo bi σ s) (rotT σ s θ T - blk bo bi σ s) =
      ip (T - blk bo bi σ s) (T - blk bo bi σ s) := by
  have h1 := cay_intertwine (gen_skew bo θ) (gen_skew bi θ) (gen_mul_blk (bo := bo) (σ := σ) (s := s) θ)
  have h2 : rotT σ s θ T - blk bo bi σ s =
      (cay (gen bo bo σ s θ))ᵀ * (T - blk bo bi σ s) * ((cay (gen bo bi σ s θ))ᵀ)ᵀ := by
    rw [Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, h1]; rfl
  rw [h2]
  refine ip_orth ?_ ?_ _ _
  · rw [Matrix.transpose_transpose]; exact (cay_orth (gen_skew bo θ)).2
  · rw [Matrix.transpose_transpose]; exact (cay_orth (gen_skew bi θ)).2

theorem rank_rotT (θ : Fin r × Fin bi → ℝ) (T : Matrix (Fin r ⊕ Fin bo) (Fin r ⊕ Fin bi) ℝ) :
    (rotT σ s θ T).rank = T.rank := by
  have h1 : IsUnit (cay (gen bo bi σ s θ)).det := by
    have := congrArg Matrix.det (cay_orth (gen_skew (bo := bo) (σ := σ) (s := s) bi θ)).2
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  have h2 : IsUnit (cay (gen bo bo σ s θ))ᵀ.det := by
    have := congrArg Matrix.det (cay_orth (gen_skew (bo := bo) (σ := σ) (s := s) bo θ)).1
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  rw [rotT, Matrix.rank_mul_eq_left_of_isUnit_det _ _ h1, Matrix.rank_mul_eq_right_of_isUnit_det _ _ h2]

/-- A function `t g(t)` with `g` continuous at `0`. -/
theorem hasDerivAt_mul_self {g : ℝ → ℝ} (hg : ContinuousAt g 0) : HasDerivAt (fun t => t * g t) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h1 : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : t ≠ 0 := ht
  simp [this]

/-- The derivative of the symmetric combination of the off-diagonal blocks in the angles is
`-4 σ i θ`. -/
theorem rot_deriv (θ : Fin r × Fin bi → ℝ) {i : Fin r} {j : Fin bi} (h : Tie bo bi σ s i j) :
    HasDerivAt (fun t : ℝ => rotT σ s (t • θ) (blk₀ bo bi σ) (Sum.inr ⟨j, h.2.1⟩) (Sum.inl i) +
      rotT σ s (t • θ) (blk₀ bo bi σ) (Sum.inl i) (Sum.inr j)) (-(4 * σ i * θ (i, j))) 0 := by
  let Go := gen bo bo σ s θ
  let Gi := gen bo bi σ s θ
  let Bo : ℝ → Matrix (Fin r ⊕ Fin bo) (Fin r ⊕ Fin bo) ℝ := fun t => Go * (1 - t • Go)⁻¹
  let Bi : ℝ → Matrix (Fin r ⊕ Fin bi) (Fin r ⊕ Fin bi) ℝ := fun t => Gi * (1 - t • Gi)⁻¹
  have hAo : AMat Bo 0 := by
    refine (AMat.const Go).mul (AMat.inv ?_ (by simp))
    exact (AMat.const 1).sub fun a b => analyticAt_id.mul analyticAt_const
  have hAi : AMat Bi 0 := by
    refine (AMat.const Gi).mul (AMat.inv ?_ (by simp))
    exact (AMat.const 1).sub fun a b => analyticAt_id.mul analyticAt_const
  let D := blk₀ bo bi σ
  let g : ℝ → Matrix (Fin r ⊕ Fin bo) (Fin r ⊕ Fin bi) ℝ := fun t =>
    (2 : ℝ) • ((Bo t)ᵀ * D + D * Bi t) + (4 * t) • ((Bo t)ᵀ * D * Bi t)
  have hrot : ∀ t, rotT σ s (t • θ) D = D + t • g t := by
    intro t
    have e1 : cay (gen bo bo σ s (t • θ)) = 1 + (2 * t) • Bo t := by
      rw [cay_eq (det_one_sub_ne_zero (gen_skew bo _)), gen_smul, Matrix.smul_mul, smul_smul]
    have e2 : cay (gen bo bi σ s (t • θ)) = 1 + (2 * t) • Bi t := by
      rw [cay_eq (det_one_sub_ne_zero (gen_skew bi _)), gen_smul, Matrix.smul_mul, smul_smul]
    rw [rotT, e1, e2, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
    simp only [g, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_smul]
    module
  have hgA : AMat g 0 := by
    have h1 := (hAo.transpose.mul (AMat.const D)).add ((AMat.const D).mul hAi)
    have h2 := (hAo.transpose.mul (AMat.const D)).mul hAi
    intro a b
    exact (analyticAt_const.mul (h1 a b)).add ((analyticAt_const.mul analyticAt_id).mul (h2 a b))
  have hD1 : ∀ a b, D (Sum.inr a) (Sum.inl b) = 0 := fun _ _ => rfl
  have hD2 : ∀ a b, D (Sum.inl a) (Sum.inr b) = 0 := fun _ _ => rfl
  have h1 := hasDerivAt_mul_self (g := fun t => g t (Sum.inr ⟨j, h.2.1⟩) (Sum.inl i) + g t (Sum.inl i) (Sum.inr j))
    ((hgA _ _).continuousAt.add (hgA _ _).continuousAt)
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · show rotT σ s (t • θ) D (Sum.inr ⟨j, h.2.1⟩) (Sum.inl i) + rotT σ s (t • θ) D (Sum.inl i) (Sum.inr j) = _
    rw [hrot]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hD1, hD2]; ring
  · have hB0 : Bo 0 = Go := by simp [Bo]
    have hB0' : Bi 0 = Gi := by simp [Bi]
    have e1 : Goᵀ * D = Matrix.fromBlocks 0 0 (-((Matrix.of fun i (j : Fin bo) => ang bo σ s θ i j.val)ᵀ * Matrix.diagonal σ)) 0 := by
      show (gen bo bo σ s θ)ᵀ * blk₀ bo bi σ = _
      rw [gen_skew, gen, blk₀, Matrix.neg_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
      simp
    have e2 : D * Gi = Matrix.fromBlocks 0 (-(Matrix.diagonal σ * Matrix.of fun i (j : Fin bi) => ang bo σ s θ i j.val)) 0 0 := by
      show blk₀ bo bi σ * gen bo bi σ s θ = _
      rw [gen, blk₀, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_neg, neg_zero]
    have e3 : g 0 = (2 : ℝ) • (Goᵀ * D + D * Gi) := by
      simp only [g, hB0, hB0', mul_zero, zero_smul, add_zero]
    show g 0 (Sum.inr ⟨j, h.2.1⟩) (Sum.inl i) + g 0 (Sum.inl i) (Sum.inr j) = _
    rw [e3, e1, e2]
    have h2 : ang bo σ s θ i j.val = θ (i, j) := ang_of_tie h
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂,
      Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.zero_apply, smul_eq_mul, h2]
    ring

end LinearFlow
