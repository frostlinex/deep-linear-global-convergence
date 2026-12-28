module

public import LinearFlow.Sharp.Tools

/-!
# The network of Proposition 9.4(b)

The widths are `2, 1, …, 1, 2` with at least three layers, `X = 1` and `Y = diag(1, 0)`. In the
notation of the paper `A 0 = (H, H₀)`, `A (N-1) = (V, V₀)ᵀ` and `Θ` is the product of the other
factors.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp MeasureTheory
open DefinableGradient
open scoped RealInnerProductSpace ENNReal

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ} {N : ℕ}

/-- The entry `(a, b)` of the factor `i` as a linear form. It is zero outside the range. -/
def entL (d : ℕ → ℕ) (N i a b : ℕ) : Point (nPar d N) →L[ℝ] ℝ :=
  if h : i < N ∧ a < d (i + 1) ∧ b < d i then
    EuclideanSpace.proj (𝕜 := ℝ) (idxEquiv d N ⟨⟨i, h.1⟩, ⟨a, h.2.1⟩, ⟨b, h.2.2⟩⟩) else 0

theorem entL_apply (W : Point (nPar d N)) {i a b : ℕ} (hi : i < N) (ha : a < d (i + 1)) (hb : b < d i) :
    entL d N i a b W = W (idxEquiv d N ⟨⟨i, hi⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩) := by
  rw [entL, dite_eq_left ⟨hi, ha, hb⟩]; rfl

theorem fac_ent (W : Point (nPar d N)) {i : ℕ} (hi : i < N) (a : Fin (d (i + 1))) (b : Fin (d i)) :
    fac W i a b = entL d N i a b W := by
  rw [entL_apply W hi a.2 b.2]; exact fac_apply W hi a b

theorem ext_ent {W W' : Point (nPar d N)}
    (h : ∀ i a b, i < N → a < d (i + 1) → b < d i → entL d N i a b W = entL d N i a b W') : W = W' :=
  ext_idx fun i hi a b => by
    have := h i a b hi a.2 b.2
    rwa [entL_apply W hi a.2 b.2, entL_apply W' hi a.2 b.2] at this

/-- The parameters with given entries. -/
def ofEnt (d : ℕ → ℕ) (N : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : Point (nPar d N) :=
  vec N fun i => Matrix.of fun a b => f i a b

theorem ent_ofEnt (f : ℕ → ℕ → ℕ → ℝ) {i a b : ℕ} (hi : i < N) (ha : a < d (i + 1)) (hb : b < d i) :
    entL d N i a b (ofEnt d N f) = f i a b := by
  rw [entL_apply _ hi ha hb, ofEnt, vec_apply]; rfl

/-- The widths `2, 1, …, 1, 2` with at least three layers. -/
structure Narrow (d : ℕ → ℕ) (N : ℕ) : Prop where
  three : 3 ≤ N
  first : d 0 = 2
  last : d N = 2
  mid : ∀ i, 0 < i → i < N → d i = 1

/-- Such widths exist for every `N ≥ 3`. -/
theorem exists_narrow (hN : 3 ≤ N) : ∃ d, Narrow d N :=
  ⟨fun i => if i = 0 ∨ i = N then 2 else 1, hN, by simp, by simp, fun i h1 h2 => by
    have : ¬ (i = 0 ∨ i = N) := by omega
    simp [this]⟩

/-- `X = 1`. -/
def dataX (d : ℕ → ℕ) : Matrix (Fin (d 0)) (Fin 2) ℝ := idPat (d 0) 2

/-- `Y = diag(1, 0)`. -/
def dataY (d : ℕ → ℕ) (N : ℕ) : Matrix (Fin (d N)) (Fin 2) ℝ :=
  Matrix.of fun a b => if a.val = 0 ∧ b.val = 0 then 1 else 0

theorem sum_one {m : ℕ} (h : m = 1) (f : Fin m → ℝ) : ∑ j, f j = f ⟨0, by omega⟩ := by
  subst h; simp

theorem sum_two {m : ℕ} (h : m = 2) (f : Fin m → ℝ) : ∑ j, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst h; exact Fin.sum_univ_two f

/-- `(H, H₀)`. -/
def cH (d : ℕ → ℕ) (N b : ℕ) : Point (nPar d N) →L[ℝ] ℝ := entL d N 0 0 b

/-- `(V, V₀)`. -/
def cV (d : ℕ → ℕ) (N a : ℕ) : Point (nPar d N) →L[ℝ] ℝ := entL d N (N - 1) a 0

/-- The inner factors. -/
def cW (d : ℕ → ℕ) (N j : ℕ) : Point (nPar d N) →L[ℝ] ℝ := entL d N j 0 0

/-- The product of the inner factors from position `k` on. -/
def inner (d : ℕ → ℕ) (N k : ℕ) (W : Point (nPar d N)) : ℝ := ∏ j ∈ Finset.Ico k (N - 1), cW d N j W

namespace Narrow
variable (h : Narrow d N)
include h

theorem pre_mid (W : Point (nPar d N)) {l : ℕ} (hl : 1 ≤ l) (hlN : l ≤ N - 1) (a : Fin (d l)) (b : Fin 2) :
    pre (dataX d) (fac W) l a b = (∏ j ∈ Finset.Ico 1 l, cW d N j W) * cH d N b W := by
  have h3 := h.three
  induction l, hl using Nat.le_induction with
  | base =>
    have ha : a.val = 0 := by have := a.2; have h5 := h.mid 1 one_pos (by omega); omega
    rw [pre_succ, pre_zero, Matrix.mul_apply, Finset.sum_eq_single ⟨b.val, by rw [h.first]; exact b.2⟩]
    · rw [fac_ent W (by omega), ha, Finset.Ico_self, Finset.prod_empty, one_mul]
      simp [dataX, idPat, cH]
    · intro j _ hj
      have : j.val ≠ b.val := fun h => hj (Fin.ext h)
      simp [dataX, idPat, this]
    · simp
  | succ l hl ih =>
    have ha : a.val = 0 := by have := a.2; have h5 := h.mid (l + 1) (by omega) (by omega); omega
    rw [pre_succ, Matrix.mul_apply, sum_one (h.mid l (by omega) (by omega)), ih (by omega), fac_ent W (by omega), ha,
      Finset.prod_Ico_succ_top hl]
    show cW d N l W * _ = _
    ring

/-- The product of the factors. -/
theorem pre_last (W : Point (nPar d N)) (a : Fin (d N)) (b : Fin 2) :
    pre (dataX d) (fac W) N a b = cV d N a W * inner d N 1 W * cH d N b W := by
  have h3 := h.three
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  rw [pre_succ, Matrix.mul_apply, sum_one (h.mid L (by omega) (by omega)), h.pre_mid W (by omega) (by omega),
    fac_ent W (by omega)]
  simp only [cV, inner, Nat.add_sub_cancel]
  ring

/-- The loss: `½ ((VΘH - 1)² + (VΘH₀)² + (V₀ΘH)² + (V₀ΘH₀)²)`. -/
theorem loss_eq (W : Point (nPar d N)) : loss (dataX d) (dataY d N) W =
    1 / 2 * ((cV d N 0 W * inner d N 1 W * cH d N 0 W - 1) ^ 2 + (cV d N 0 W * inner d N 1 W * cH d N 1 W) ^ 2 +
      (cV d N 1 W * inner d N 1 W * cH d N 0 W) ^ 2 + (cV d N 1 W * inner d N 1 W * cH d N 1 W) ^ 2) := by
  have e : ip (pre (dataX d) (fac W) N - dataY d N) (pre (dataX d) (fac W) N - dataY d N) =
      ∑ a, ∑ b, (pre (dataX d) (fac W) N - dataY d N) a b * (pre (dataX d) (fac W) N - dataY d N) a b := rfl
  rw [loss, e, sum_two h.last]
  simp only [Fin.sum_univ_two, Matrix.sub_apply, h.pre_last]
  simp [dataY]; ring

theorem pos (i : ℕ) (hi : i ≤ N) : 0 < d i := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [h.first]; norm_num
  · rcases hi.lt_or_eq with h1 | rfl
    · rw [h.mid i h0 h1]; norm_num
    · rw [h.last]; norm_num

/-- The positions of the entries. -/
theorem range_cases {i a b : ℕ} (hi : i < N) (ha : a < d (i + 1)) (hb : b < d i) :
    (i = 0 ∧ a = 0 ∧ b < 2) ∨ (0 < i ∧ i < N - 1 ∧ a = 0 ∧ b = 0) ∨ (i = N - 1 ∧ a < 2 ∧ b = 0) := by
  have h3 := h.three
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [h.first] at hb; rw [h.mid 1 one_pos (by omega)] at ha; left; omega
  · rw [h.mid i h0 hi] at hb
    rcases lt_or_ge i (N - 1) with h1 | h1
    · rw [h.mid (i + 1) (by omega) (by omega)] at ha; right; left; omega
    · have : i = N - 1 := by omega
      subst this
      rw [show N - 1 + 1 = N by omega, h.last] at ha; right; right; omega

/-- Two parameter vectors with the same coordinates are equal. -/
theorem ext_coord {W W' : Point (nPar d N)} (h1 : ∀ b < 2, cH d N b W = cH d N b W')
    (h2 : ∀ j, 0 < j → j < N - 1 → cW d N j W = cW d N j W') (h3 : ∀ a < 2, cV d N a W = cV d N a W') : W = W' := by
  refine ext_ent fun i a b hi ha hb => ?_
  rcases h.range_cases hi ha hb with ⟨rfl, rfl, hb⟩ | ⟨h0, h4, rfl, rfl⟩ | ⟨rfl, ha, rfl⟩
  · exact h1 b hb
  · exact h2 i h0 h4
  · exact h3 a ha

/-- The squared norms of the factors. -/
theorem ip_fac (W : Point (nPar d N)) : ip (fac W 0) (fac W 0) = cH d N 0 W ^ 2 + cH d N 1 W ^ 2 ∧
    (∀ j, 0 < j → j < N - 1 → ip (fac W j) (fac W j) = cW d N j W ^ 2) ∧
    ip (fac W (N - 1)) (fac W (N - 1)) = cV d N 0 W ^ 2 + cV d N 1 W ^ 2 := by
  have h3 := h.three
  refine ⟨?_, fun j h0 hj => ?_, ?_⟩
  · have e : ip (fac W 0) (fac W 0) = ∑ a, ∑ b, fac W 0 a b * fac W 0 a b := rfl
    rw [e, sum_one (h.mid 1 one_pos (by omega)), sum_two h.first]
    simp only [fac_ent W (by omega : 0 < N)]
    simp only [cH]; ring
  · have e : ip (fac W j) (fac W j) = ∑ a, ∑ b, fac W j a b * fac W j a b := rfl
    rw [e, sum_one (h.mid (j + 1) (by omega) (by omega)), sum_one (h.mid j (by omega) (by omega))]
    simp only [fac_ent W (by omega : j < N)]
    simp only [cW]; ring
  · have e : ip (fac W (N - 1)) (fac W (N - 1)) = ∑ a, ∑ b, fac W (N - 1) a b * fac W (N - 1) a b := rfl
    rw [e, sum_two (by rw [show N - 1 + 1 = N by omega]; exact h.last)]
    simp only [sum_one (h.mid (N - 1) (by omega) (by omega)), fac_ent W (by omega : N - 1 < N)]
    simp only [cV]; ring

end Narrow

/-! ### The symmetry -/

/-- The sign change at a position. -/
def flipAt (p : Idx d N) : ℝ ≃ₗᵢ[ℝ] ℝ :=
  if (p.1.val = 0 ∧ p.2.2.val = 0) ∨ (p.1.val = N - 1 ∧ p.2.1.val = 0)
  then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- The entries `H` and `V` change their sign. -/
def flip (d : ℕ → ℕ) (N : ℕ) : Point (nPar d N) ≃ₗᵢ[ℝ] Point (nPar d N) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun k => flipAt ((idxEquiv d N).symm k)

theorem ent_flip (W : Point (nPar d N)) {i a b : ℕ} (hi : i < N) (ha : a < d (i + 1)) (hb : b < d i) :
    entL d N i a b (flip d N W) =
      if (i = 0 ∧ b = 0) ∨ (i = N - 1 ∧ a = 0) then -entL d N i a b W else entL d N i a b W := by
  rw [entL_apply _ hi ha hb, entL_apply _ hi ha hb, flip, LinearIsometryEquiv.piLpCongrRight_apply]
  show flipAt ((idxEquiv d N).symm (idxEquiv d N ⟨⟨i, hi⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩)) _ = _
  rw [Equiv.symm_apply_apply, flipAt]
  split_ifs <;> simp

namespace Narrow
variable (h : Narrow d N)
include h

theorem coord_flip (W : Point (nPar d N)) : cH d N 0 (flip d N W) = -cH d N 0 W ∧
    cH d N 1 (flip d N W) = cH d N 1 W ∧ cV d N 0 (flip d N W) = -cV d N 0 W ∧
    cV d N 1 (flip d N W) = cV d N 1 W ∧ ∀ j, 0 < j → j < N - 1 → cW d N j (flip d N W) = cW d N j W := by
  have h3 := h.three
  have e1 : d (0 + 1) = 1 := h.mid 1 one_pos (by omega)
  have e2 := h.mid (N - 1) (by omega) (by omega)
  have e3 : d (N - 1 + 1) = 2 := by rw [show N - 1 + 1 = N by omega]; exact h.last
  refine ⟨?_, ?_, ?_, ?_, fun j h0 hj => ?_⟩
  · rw [cH, ent_flip W (by omega) (by omega) (by rw [h.first]; omega)]; simp
  · rw [cH, ent_flip W (by omega) (by omega) (by rw [h.first]; omega)]
    exact ite_eq_right (by omega)
  · rw [cV, ent_flip W (by omega) (by omega) (by omega)]; simp
  · rw [cV, ent_flip W (by omega) (by omega) (by omega)]
    exact ite_eq_right (by omega)
  · rw [cW, ent_flip W (by omega) (by rw [h.mid (j + 1) (by omega) (by omega)]; omega)
      (by rw [h.mid j (by omega) (by omega)]; omega)]
    exact ite_eq_right (by omega)

theorem inner_flip (W : Point (nPar d N)) : inner d N 1 (flip d N W) = inner d N 1 W :=
  Finset.prod_congr rfl fun j hj => by
    have := Finset.mem_Ico.1 hj
    exact (h.coord_flip W).2.2.2.2 j (by omega) this.2

theorem loss_flip (W : Point (nPar d N)) :
    loss (dataX d) (dataY d N) (flip d N W) = loss (dataX d) (dataY d N) W := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h.coord_flip W
  rw [h.loss_eq, h.loss_eq, h1, h2, h3, h4, h.inner_flip]; ring

/-- The fixed points of the symmetry are the points with `H = V = 0`. -/
theorem flip_eq_iff (W : Point (nPar d N)) : flip d N W = W ↔ cH d N 0 W = 0 ∧ cV d N 0 W = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.coord_flip W
  constructor
  · intro e
    rw [e] at h1 h3
    constructor <;> linarith
  · rintro ⟨e1, e2⟩
    refine h.ext_coord (fun b hb => ?_) (fun j h0 hj => h5 j h0 hj) fun a ha => ?_
    · interval_cases b
      · rw [h1, e1, neg_zero]
      · exact h2
    · interval_cases a
      · rw [h3, e2, neg_zero]
      · exact h4

/-- The subspace `H = V = 0` is invariant under the flow. -/
theorem subspace_invariant {x : ℝ → Point (nPar d N)}
    (hx : IsFlowLine (loss (dataX d) (dataY d N)) univ x) (h0 : cH d N 0 (x 0) = 0 ∧ cV d N 0 (x 0) = 0)
    {t : ℝ} (ht : 0 ≤ t) : cH d N 0 (x t) = 0 ∧ cV d N 0 (x t) = 0 :=
  (h.flip_eq_iff _).1 (flow_fixed analytic_loss (flip d N) h.loss_flip hx ((h.flip_eq_iff _).2 h0) ht)

end Narrow
end LinearFlow
