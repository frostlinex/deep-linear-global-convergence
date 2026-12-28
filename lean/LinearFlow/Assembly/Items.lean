module

public import LinearFlow.Assembly.Package
public import LinearFlow.Assembly.Constants
public import LinearFlow.Assembly.Dual
public import Mathlib.Topology.Bases

/-!
# Items (1)-(7) of Section 5.1

`Frozen` collects the items that do not depend on the piece, the box, the slopes and the entry
time. They are taken from countable sets: `Code` is a countable type and `decode` interprets it.
`exists_code` shows that every solution of Theorem B has a code.
-/

@[expose] public section


open Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {n ℓ : ℕ} {O : Set (Point n)}

/-- Pattern, endpoint functions, ball, matrix `Ξ`, the numbers `ν`, `g`, the frame `U` and the
diagonal entries `A`. -/
structure Frozen (n ℓ : ℕ) (O : Set (Point n)) where
  m : ℕ
  blk : Fin n → ℕ
  c : ℕ → Fin n
  H : Fin ℓ → LocalFun O
  y₀ : Point n
  r₀ : ℝ
  Ξ : Point n →L[ℝ] Point ℓ
  ν : ℝ
  g : ℝ
  U : Fin n → Point n
  A : Fin n → ℝ

namespace Frozen
variable (z : Frozen n ℓ O) (γ : ℝ)

/-- The parameters that are functions of the frozen items and of `γ`. -/
def κ : ℝ := κOf z.ν ‖z.Ξ‖
def ε : ℝ := εOf n γ z.g z.κ
def δ : ℝ := δOf z.g (z.ε γ)
def D : FrameData n where
  m := z.m
  blk := z.blk
  c := z.c
  U := z.U
  A := z.A
  η := ηOf n (z.ε γ) z.ν ‖z.Ξ‖
  Bd := BdOf n (z.ε γ)
def ball : Set (Point n) := Metric.ball z.y₀ z.r₀

/-- The conditions on the frozen items that do not mention a solution. -/
structure Static (k k₀ : ℕ) : Prop where
  ball_sub : Metric.closedBall z.y₀ z.r₀ ⊆ O
  ball_dom : ∀ i, Metric.closedBall z.y₀ z.r₀ ⊆ (z.H i).dom
  blk_le : ∀ a, z.blk a ≤ z.m
  m_le : z.m ≤ n
  ν_pos : 0 < z.ν
  g_pos : 0 < z.g
  gap : ∀ a, z.A a ≠ 0 → z.g ≤ |z.A a|
  bdd : ∀ a, |z.A a| ≤ 1 / z.g
  inv : ∀ a, z.blk a ≠ 0 → z.A a ≠ 0
  orth : Orthonormal ℝ z.U
  dual : DualBound z.blk z.A z.U z.Ξ z.ν
  endpoint : ∀ y ∈ z.ball, ‖toPointL (fun i => fderiv ℝ (z.H i).toFun y) - z.Ξ‖ ≤ δhOf n z.ν
  neg_card : Fintype.card {a : Fin n // z.A a < 0} + k + k₀ = n
  ker_card : (kerSet z.blk z.A).ncard = k₀

/-- What a solution satisfies for the frozen items, for large `s`. -/
structure Dyn (S : OMinimal) (F : Point n → ℝ) (N : ℕ) (x : ℝ → Point n) : Prop where
  flow : IsFlowLine F O x
  tame : Tame S x
  limit : ∃ xs ∈ z.ball, Tendsto x atTop (𝓝 xs) ∧ (∀ i, (z.H i).toFun xs = 0) ∧
    ∀ᶠ s in atTop, Terminal F x xs N s
  diff : ∀ᶠ s in atTop, ∀ μ, Admissible z.m ((z.D γ).sc F (logTime x s) (Real.exp s)) μ → ∀ ξ,
    DiffEst (z.D γ).η z.m z.blk ((z.D γ).sc F (logTime x s) (Real.exp s)) z.A z.U ξ
      (yv z.blk (fun j => spaceDeriv F j (state x s)) μ z.U ξ)
      (wv z.blk (fun j => spaceDeriv F j (state x s)) μ z.U ξ)
  inf : ∀ i ≤ z.m, i ≠ 0 → Tendsto (fun s => scaleOf F z.c i (state x s)) atTop atTop
  slope : ∀ i ≤ z.m, ∃ χ ∈ Icc (0:ℝ) 1, Tendsto (fun s =>
    deriv (fun s => scaleOf F z.c i (state x s)) s / scaleOf F z.c i (state x s)) atTop (𝓝 χ)
  smooth : ∀ i ≤ z.m, ∀ᶠ s in atTop, DifferentiableAt ℝ (fun s => scaleOf F z.c i (state x s)) s

end Frozen

/-! ### The countable type of codes -/

instance : Nonempty {R : Fin n → Point n // Orthonormal ℝ R} :=
  ⟨⟨EuclideanSpace.basisFun (Fin n) ℝ, OrthonormalBasis.orthonormal _⟩⟩

/-- Codes for the frozen items. -/
abbrev Code (n ℓ : ℕ) (𝓗 : Set (LocalFun O)) : Type _ :=
  (ℕ × (Fin n → ℕ) × (Fin n → Fin n)) × ((Fin ℓ → 𝓗) × (ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ × (Fin n → ℚ)

/-- Extend the choice of representatives to all block numbers. -/
def extC (hn : 0 < n) (c : Fin n → Fin n) (i : ℕ) : Fin n := if h : i - 1 < n then c ⟨i - 1, h⟩ else ⟨0, hn⟩

/-- Interpretation of a code. The centers, matrices and frames run through dense sequences. -/
def decode {𝓗 : Set (LocalFun O)} (hn : 0 < n) (a : Code n ℓ 𝓗) : Frozen n ℓ O where
  m := a.1.1
  blk := a.1.2.1
  c := extC hn a.1.2.2
  H := fun i => (a.2.1.1 i).1
  y₀ := TopologicalSpace.denseSeq (Point n) a.2.1.2.1.1
  r₀ := 1 / ((a.2.1.2.1.2 : ℝ) + 1)
  Ξ := TopologicalSpace.denseSeq (Point n →L[ℝ] Point ℓ) a.2.1.2.2
  ν := 1 / ((a.2.2.1.1 : ℝ) + 1)
  g := 1 / ((a.2.2.1.2 : ℝ) + 1)
  U := (TopologicalSpace.denseSeq {R : Fin n → Point n // Orthonormal ℝ R} a.2.2.2.1).1
  A := fun i => (a.2.2.2.2 i : ℝ)

/-! ### Approximation lemmas -/

theorem norm_toPointL_sub_le (f f' : Fin ℓ → (Point n →L[ℝ] ℝ)) :
    ‖toPointL f - toPointL f'‖ ≤ ∑ i, ‖f i - f' i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (norm_le_sum_abs _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (f i - f' i).le_opNorm v

/-- A rational diagonal entry close to `A^*`, with the same zeros and signs. -/
theorem exists_rat_entry {A g δ : ℝ} (hg : 0 < g) (hδ : 0 < δ)
    (hA : A ≠ 0 → 2 * g ≤ |A| ∧ |A| ≤ 1 / (2 * g)) :
    ∃ q : ℚ, |(q:ℝ) - A| < δ ∧ ((q:ℝ) = 0 ↔ A = 0) ∧ ((q:ℝ) < 0 ↔ A < 0) ∧
      ((q:ℝ) ≠ 0 → g ≤ |(q:ℝ)|) ∧ |(q:ℝ)| ≤ 1 / g := by
  by_cases h0 : A = 0
  · refine ⟨0, by simpa [h0] using hδ, by simp [h0], by simp [h0], by simp, by simp; positivity⟩
  obtain ⟨h1, h2⟩ := hA h0
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show A - min δ (min g (1 / (2 * g))) < A by
    have : 0 < min δ (min g (1 / (2 * g))) := by positivity
    linarith)
  have e1 : |(q:ℝ) - A| < min δ (min g (1 / (2 * g))) := by rw [abs_lt]; constructor <;> linarith
  have e2 : |(q:ℝ) - A| < δ := e1.trans_le (min_le_left _ _)
  have e3 : |(q:ℝ) - A| < g := e1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : |(q:ℝ) - A| < 1 / (2 * g) := e1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have e5 : g ≤ |(q:ℝ)| := by
    have := abs_sub_abs_le_abs_sub A (q:ℝ)
    rw [abs_sub_comm] at this; linarith
  have e6 : |(q:ℝ)| ≤ 1 / g := by
    have h3 := abs_sub_abs_le_abs_sub (q:ℝ) A
    have h4 : 1 / g = 1 / (2 * g) + 1 / (2 * g) := by field_simp; norm_num
    linarith
  have hq0 : (q:ℝ) ≠ 0 := fun h => by rw [h, abs_zero] at e5; linarith
  refine ⟨q, e2, iff_of_false hq0 h0, ?_, fun _ => e5, e6⟩
  constructor
  · intro hq
    by_contra hcon
    have h3 : 0 < A := lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm h0)
    rw [abs_of_pos h3] at h1
    have := (abs_lt.1 e3).1; linarith
  · intro hA'
    rw [abs_of_neg hA'] at h1
    have := (abs_lt.1 e3).2; linarith

theorem Admissible.congr {m : ℕ} {a a' : ℕ → ℝ} {μ : ℕ → ℝ} (h : Admissible m a μ)
    (he : ∀ i ≤ m, a i = a' i) : Admissible m a' μ := fun i hi => by
  rw [← he i hi.le]; exact h i hi

theorem DiffEst.congr {η : ℝ} {m : ℕ} {blk : Fin n → ℕ} {a a' : ℕ → ℝ} {A : Fin n → ℝ}
    {U : Fin n → Point n} {ξ y w : Point n} (h : DiffEst η m blk a A U ξ y w)
    (he : ∀ i ≤ m, a i = a' i) : DiffEst η m blk a' A U ξ y w :=
  ⟨h.space, fun i hi => by rw [← he i hi]; exact h.block i hi⟩

/-- The negative, positive and zero entries of `A^*` add up to `n`. -/
theorem card_signs {blk : Fin n → ℕ} {A : Fin n → ℝ} (hinv : ∀ a, blk a ≠ 0 → A a ≠ 0) :
    Fintype.card {a : Fin n // A a < 0} + Fintype.card {a : Fin n // 0 < A a} + (kerSet blk A).ncard = n := by
  classical
  have h0 : kerSet blk A = {a | A a = 0} := by
    ext a; constructor
    · exact fun h => h.2
    · exact fun h => ⟨by by_contra hb; exact hinv a hb h, h⟩
  have h1 : (kerSet blk A).ncard = Fintype.card {a : Fin n // A a = 0} := by
    rw [h0, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; rfl
  rw [h1, Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
  have h2 : ∑ a : Fin n, ((if A a < 0 then 1 else 0) + (if 0 < A a then 1 else 0) + if A a = 0 then 1 else 0) = n := by
    have h3 : ∀ a ∈ (Finset.univ : Finset (Fin n)), ((if A a < 0 then 1 else 0) +
        (if 0 < A a then 1 else 0) + if A a = 0 then 1 else 0) = 1 := by
      intro a _
      rcases lt_trichotomy (A a) 0 with h | h | h
      · simp [h, h.not_gt, h.ne]
      · simp [h]
      · simp [h, h.not_gt, h.ne']
    rw [Finset.sum_congr rfl h3]
    simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
  simpa [Finset.sum_boole] using h2

end LinearFlow
