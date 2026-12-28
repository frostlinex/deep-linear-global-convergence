module

public import LinearFlow.Chart.Form
public import LinearFlow.Rates.Tools
public import LinearFlow.Network.FNorm

/-!
# Local estimates for Proposition 10.1

Let `T` be close to the critical product `diag(S, 0)` and let `E = T - M`. If `E Tᵀ` and `Tᵀ E` are `O(g)`, and the
symmetric combination of the off-diagonal entries of tied pairs vanishes, then the fitted blocks deviate from
their critical values by `O(g)`. This is the first estimate in (10.2). It leads to the exponents `1/2` and
`1 - 1/N`.
-/

@[expose] public section


open Matrix Set Filter Topology Asymptotics

noncomputable section
namespace LinearFlow

variable {α : Type*} {l : Filter α}

/-- `|A x| = O(h x)` along the filter. -/
def OM {a c : Type*} [Fintype a] [Fintype c] (l : Filter α) (A : α → Matrix a c ℝ) (h : α → ℝ) : Prop :=
  (fun x => fn (A x)) =O[l] h

namespace OM
variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c] {h h' : α → ℝ}

theorem of_le {A : α → Matrix a c ℝ} {f : α → ℝ} (hf : ∀ x, fn (A x) ≤ f x) (hh : f =O[l] h) : OM l A h :=
  (IsBigO.of_bound 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (fn_nonneg _), one_mul]
    exact (hf x).trans (le_abs_self _))).trans hh

theorem add {A B : α → Matrix a c ℝ} (hA : OM l A h) (hB : OM l B h) : OM l (fun x => A x + B x) h :=
  of_le (fun _ => fn_add_le _ _) (IsBigO.add hA hB)

theorem neg {A : α → Matrix a c ℝ} (hA : OM l A h) : OM l (fun x => -A x) h :=
  of_le (f := fun x => fn (A x)) (fun x => by rw [← neg_one_smul ℝ (A x), fn_smul]; simp) hA

theorem sub {A B : α → Matrix a c ℝ} (hA : OM l A h) (hB : OM l B h) : OM l (fun x => A x - B x) h := by
  have := hA.add hB.neg
  simpa only [← sub_eq_add_neg] using this

theorem mul {A : α → Matrix a b ℝ} {B : α → Matrix b c ℝ} (hA : OM l A h) (hB : OM l B h') :
    OM l (fun x => A x * B x) fun x => h x * h' x :=
  of_le (fun _ => fn_mul_le _ _) (IsBigO.mul hA hB)

theorem transpose {A : α → Matrix a c ℝ} (hA : OM l A h) : OM l (fun x => (A x)ᵀ) h :=
  of_le (f := fun x => fn (A x)) (fun _ => (fn_transpose _).le) hA

theorem mono {A : α → Matrix a c ℝ} (hA : OM l A h) (hh : h =O[l] h') : OM l A h' := IsBigO.trans hA hh

theorem const (A : Matrix a c ℝ) : OM l (fun _ => A) fun _ => 1 := isBigO_const_const _ one_ne_zero _

theorem congr' {A B : α → Matrix a c ℝ} (hA : OM l A h) (e : ∀ᶠ x in l, B x = A x) : OM l B h := by
  refine IsBigO.congr' hA ?_ EventuallyEq.rfl
  filter_upwards [e] with x hx using by rw [hx]

theorem entry {A : α → Matrix a c ℝ} (hA : OM l A h) (i : a) (j : c) : (fun x => A x i j) =O[l] h :=
  (IsBigO.of_bound 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (fn_nonneg _), one_mul]
    exact abs_entry_le _ i j)).trans hA

theorem of_entries {A : α → Matrix a c ℝ} (hA : ∀ i j, (fun x => A x i j) =O[l] h) : OM l A h :=
  of_le (fun x => fn_le_sum (A x)) (IsBigO.fun_sum fun (z : a × c) _ => (hA z.1 z.2).abs_left)

theorem pow [DecidableEq a] {A : α → Matrix a a ℝ} (hA : OM l A h) (k : ℕ) : OM l (fun x => A x ^ k) fun x => h x ^ k := by
  induction k with
  | zero => simpa using OM.const (l := l) (1 : Matrix a a ℝ)
  | succ k ih => simpa only [pow_succ] using ih.mul hA

end OM

/-- `f = O(g) + o(δ)`. -/
def Qo (l : Filter α) (g δ f : α → ℝ) : Prop := ∃ u v : α → ℝ, (∀ᶠ x in l, f x = u x + v x) ∧ u =O[l] g ∧ v =o[l] δ

namespace Qo
variable {g δ f f' : α → ℝ}

theorem of_O (h : f =O[l] g) : Qo l g δ f := ⟨f, fun _ => 0, by simp, h, isLittleO_zero _ _⟩
theorem of_o (h : f =o[l] δ) : Qo l g δ f := ⟨fun _ => 0, f, by simp, isBigO_zero _ _, h⟩

theorem add (h : Qo l g δ f) (h' : Qo l g δ f') : Qo l g δ fun x => f x + f' x := by
  obtain ⟨u, v, e, hu, hv⟩ := h
  obtain ⟨u', v', e', hu', hv'⟩ := h'
  exact ⟨fun x => u x + u' x, fun x => v x + v' x, by filter_upwards [e, e'] with x h h' using by rw [h, h']; ring,
    hu.add hu', hv.add hv'⟩

theorem const_mul (h : Qo l g δ f) (c : ℝ) : Qo l g δ fun x => c * f x := by
  obtain ⟨u, v, e, hu, hv⟩ := h
  exact ⟨fun x => c * u x, fun x => c * v x, by filter_upwards [e] with x h using by rw [h]; ring,
    hu.const_mul_left c, hv.const_mul_left c⟩

theorem congr' (h : Qo l g δ f) (e : ∀ᶠ x in l, f' x = f x) : Qo l g δ f' := by
  obtain ⟨u, v, e', hu, hv⟩ := h
  exact ⟨u, v, by filter_upwards [e, e'] with x h h' using h.trans h', hu, hv⟩

/-- If `δ` is bounded by a finite sum of terms `O(g) + o(δ)`, then `δ = O(g)`. -/
theorem absorb {ι : Type*} [Fintype ι] {F : ι → α → ℝ} (hF : ∀ z, Qo l g δ (F z)) (hδ : ∀ x, 0 ≤ δ x)
    (hle : ∀ᶠ x in l, δ x ≤ ∑ z, |F z x|) : δ =O[l] g := by
  choose u v e hu hv using hF
  have hv' : (fun x => ∑ z, |v z x|) =o[l] δ := IsLittleO.fun_sum fun z _ => (hv z).abs_left
  have hu' : (fun x => ∑ z, |u z x|) =O[l] g := IsBigO.fun_sum fun z _ => (hu z).abs_left
  refine (IsBigO.of_bound 2 ?_).trans hu'
  filter_upwards [hle, eventually_all.2 e, hv'.def (show (0:ℝ) < 1 / 2 by norm_num)] with x h1 h2 h3
  have hs1 : 0 ≤ ∑ z, |v z x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs2 : 0 ≤ ∑ z, |u z x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs1, abs_of_nonneg (hδ x)] at h3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs2, abs_of_nonneg (hδ x)]
  have h4 : ∑ z, |F z x| ≤ ∑ z, |u z x| + ∑ z, |v z x| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => by rw [h2 z]; exact abs_add_le _ _
  linarith

end Qo

variable {r bo bi : ℕ} {σ : Fin r → ℝ} {s : ℕ → ℝ}

/-! ### Entries of `Tᵀ E` and `E Tᵀ` -/

theorem diag_sum (i : Fin r) (f : Fin r → ℝ) : ∑ m, Matrix.diagonal σ m i * f m = σ i * f i := by
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
  · intro m _ hm; rw [Matrix.diagonal_apply_ne _ hm, zero_mul]
  · simp

theorem te_ll (T : BM r bo bi) (i k : Fin r) : (Tᵀ * (T - blk bo bi σ s)) (Sum.inl i) (Sum.inl k) =
    σ i * (T (Sum.inl i) (Sum.inl k) - Matrix.diagonal σ i k) +
      (∑ m, (T (Sum.inl m) (Sum.inl i) - Matrix.diagonal σ m i) * (T (Sum.inl m) (Sum.inl k) - Matrix.diagonal σ m k) +
        ∑ m, T (Sum.inr m) (Sum.inl i) * T (Sum.inr m) (Sum.inl k)) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, ← diag_sum i fun m => T (Sum.inl m) (Sum.inl k) - Matrix.diagonal σ m k,
    ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    show T (Sum.inl m) (Sum.inl i) * (T (Sum.inl m) (Sum.inl k) - Matrix.diagonal σ m k) = _
    ring
  · refine Finset.sum_congr rfl fun m _ => ?_
    show T (Sum.inr m) (Sum.inl i) * (T (Sum.inr m) (Sum.inl k) - 0) = _
    rw [sub_zero]

theorem te_lr (T : BM r bo bi) (i : Fin r) (j : Fin bi) : (Tᵀ * (T - blk bo bi σ s)) (Sum.inl i) (Sum.inr j) =
    σ i * T (Sum.inl i) (Sum.inr j) +
      (∑ m, (T (Sum.inl m) (Sum.inl i) - Matrix.diagonal σ m i) * T (Sum.inl m) (Sum.inr j) +
        ∑ m, T (Sum.inr m) (Sum.inr j) * T (Sum.inr m) (Sum.inl i)) -
      s j.val * (if h : j.val < bo then T (Sum.inr ⟨j.val, h⟩) (Sum.inl i) else 0) := by
  have e5 : s j.val * (if h : j.val < bo then T (Sum.inr ⟨j.val, h⟩) (Sum.inl i) else 0) =
      ∑ m, T (Sum.inr m) (Sum.inl i) * rdiag bo bi s m j := by
    by_cases hj : j.val < bo
    · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j.val, hj⟩]
      · rw [rdiag, Matrix.of_apply, ite_eq_left rfl]; ring
      · intro m _ hm
        have : m.val ≠ j.val := fun h => hm (Fin.ext h)
        rw [rdiag, Matrix.of_apply, ite_eq_right this, mul_zero]
      · simp
    · rw [dite_eq_right hj, mul_zero, Finset.sum_eq_zero]
      intro m _
      have : m.val ≠ j.val := fun h => hj (h ▸ m.2)
      rw [rdiag, Matrix.of_apply, ite_eq_right this, mul_zero]
  rw [e5, Matrix.mul_apply, Fintype.sum_sum_type, ← diag_sum i fun m => T (Sum.inl m) (Sum.inr j), ← add_assoc,
    ← Finset.sum_add_distrib, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    show T (Sum.inl m) (Sum.inl i) * (T (Sum.inl m) (Sum.inr j) - 0) = _
    ring
  · refine Finset.sum_congr rfl fun m _ => ?_
    show T (Sum.inr m) (Sum.inl i) * (T (Sum.inr m) (Sum.inr j) - rdiag bo bi s m j) = _
    ring

theorem et_rl (T : BM r bo bi) (k : Fin bo) (i : Fin r) : ((T - blk bo bi σ s) * Tᵀ) (Sum.inr k) (Sum.inl i) =
    σ i * T (Sum.inr k) (Sum.inl i) +
      (∑ m, (T (Sum.inl i) (Sum.inl m) - Matrix.diagonal σ m i) * T (Sum.inr k) (Sum.inl m) +
        ∑ m, T (Sum.inr k) (Sum.inr m) * T (Sum.inl i) (Sum.inr m)) -
      s k.val * (if h : k.val < bi then T (Sum.inl i) (Sum.inr ⟨k.val, h⟩) else 0) := by
  have e5 : s k.val * (if h : k.val < bi then T (Sum.inl i) (Sum.inr ⟨k.val, h⟩) else 0) =
      ∑ m, rdiag bo bi s k m * T (Sum.inl i) (Sum.inr m) := by
    by_cases hk : k.val < bi
    · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k.val, hk⟩]
      · rw [rdiag, Matrix.of_apply, ite_eq_left rfl]
      · intro m _ hm
        have : k.val ≠ m.val := fun h => hm (Fin.ext h.symm)
        rw [rdiag, Matrix.of_apply, ite_eq_right this, zero_mul]
      · simp
    · rw [dite_eq_right hk, mul_zero, Finset.sum_eq_zero]
      intro m _
      have : k.val ≠ m.val := fun h => hk (h ▸ m.2)
      rw [rdiag, Matrix.of_apply, ite_eq_right this, zero_mul]
  rw [e5, Matrix.mul_apply, Fintype.sum_sum_type, ← diag_sum i fun m => T (Sum.inr k) (Sum.inl m), ← add_assoc,
    ← Finset.sum_add_distrib, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    show (T (Sum.inr k) (Sum.inl m) - 0) * T (Sum.inl i) (Sum.inl m) = _
    ring
  · refine Finset.sum_congr rfl fun m _ => ?_
    show (T (Sum.inr k) (Sum.inr m) - rdiag bo bi s k m) * T (Sum.inl i) (Sum.inr m) = _
    ring

/-- The fitted deviation: `T - diag(S, 0)` with the lower right block replaced by zero. -/
def fdev (σ : Fin r → ℝ) (T : BM r bo bi) : BM r bo bi :=
  T - blk₀ bo bi σ - Matrix.fromBlocks 0 0 0 T.toBlocks₂₂

theorem fdev_ll (T : BM r bo bi) (i k : Fin r) :
    fdev σ T (Sum.inl i) (Sum.inl k) = T (Sum.inl i) (Sum.inl k) - Matrix.diagonal σ i k := by
  show T (Sum.inl i) (Sum.inl k) - Matrix.diagonal σ i k - 0 = _
  rw [sub_zero]

theorem fdev_lr (T : BM r bo bi) (i : Fin r) (j : Fin bi) :
    fdev σ T (Sum.inl i) (Sum.inr j) = T (Sum.inl i) (Sum.inr j) := by
  show T (Sum.inl i) (Sum.inr j) - 0 - 0 = _
  rw [sub_zero, sub_zero]

theorem fdev_rl (T : BM r bo bi) (k : Fin bo) (i : Fin r) :
    fdev σ T (Sum.inr k) (Sum.inl i) = T (Sum.inr k) (Sum.inl i) := by
  show T (Sum.inr k) (Sum.inl i) - 0 - 0 = _
  rw [sub_zero, sub_zero]

theorem fdev_rr (T : BM r bo bi) (k : Fin bo) (j : Fin bi) : fdev σ T (Sum.inr k) (Sum.inr j) = 0 := by
  show T (Sum.inr k) (Sum.inr j) - 0 - T (Sum.inr k) (Sum.inr j) = 0
  ring

/-- **The first estimate in (10.2).** The fitted blocks are `O(g)`. -/
theorem fitted_isBigO (hσ : ∀ i, 0 < σ i) (hs : ∀ j, 0 ≤ s j) {T : α → BM r bo bi} {g : α → ℝ}
    (hT : ∀ i j, Tendsto (fun x => T x i j) l (𝓝 (blk₀ bo bi σ i j)))
    (hsl : ∀ᶠ x in l, ∀ (i : Fin r) (j : ℕ) (h : Tie bo bi σ s i j),
      T x (Sum.inr ⟨j, h.2.1⟩) (Sum.inl i) + T x (Sum.inl i) (Sum.inr ⟨j, h.1⟩) = 0)
    (h1 : OM l (fun x => (T x - blk bo bi σ s) * (T x)ᵀ) g) (h2 : OM l (fun x => (T x)ᵀ * (T x - blk bo bi σ s)) g) :
    OM l (fun x => fdev σ (T x)) g := by
  let δ : α → ℝ := fun x => fn (fdev σ (T x))
  have hδ : OM l (fun x => fdev σ (T x)) δ := isBigO_refl _ _
  have ha : ∀ i k, (fun x => T x (Sum.inl i) (Sum.inl k) - Matrix.diagonal σ i k) =O[l] δ := fun i k =>
    (hδ.entry (Sum.inl i) (Sum.inl k)).congr_left fun x => fdev_ll _ i k
  have hb : ∀ i j, (fun x => T x (Sum.inl i) (Sum.inr j)) =O[l] δ := fun i j =>
    (hδ.entry (Sum.inl i) (Sum.inr j)).congr_left fun x => fdev_lr _ i j
  have hc : ∀ k i, (fun x => T x (Sum.inr k) (Sum.inl i)) =O[l] δ := fun k i =>
    (hδ.entry (Sum.inr k) (Sum.inl i)).congr_left fun x => fdev_rl _ k i
  have ha0 : ∀ i k, (fun x => T x (Sum.inl i) (Sum.inl k) - Matrix.diagonal σ i k) =o[l] fun _ => (1:ℝ) := fun i k =>
    (isLittleO_one_iff ℝ).2 (by
      have := (hT (Sum.inl i) (Sum.inl k)).sub_const (Matrix.diagonal σ i k)
      have e : blk₀ bo bi σ (Sum.inl i) (Sum.inl k) = Matrix.diagonal σ i k := rfl
      rwa [e, sub_self] at this)
  have hc0 : ∀ k i, (fun x => T x (Sum.inr k) (Sum.inl i)) =o[l] fun _ => (1:ℝ) := fun k i =>
    (isLittleO_one_iff ℝ).2 (hT (Sum.inr k) (Sum.inl i))
  have hq0 : ∀ k j, (fun x => T x (Sum.inr k) (Sum.inr j)) =o[l] fun _ => (1:ℝ) := fun k j =>
    (isLittleO_one_iff ℝ).2 (hT (Sum.inr k) (Sum.inr j))
  have small : ∀ {f f' : α → ℝ}, f =o[l] (fun _ => (1:ℝ)) → f' =O[l] δ → (fun x => f x * f' x) =o[l] δ := fun hf hf' => by
    simpa using hf.mul_isBigO hf'
  -- the three equations
  have qa : ∀ i k, Qo l g δ fun x => T x (Sum.inl i) (Sum.inl k) - Matrix.diagonal σ i k := by
    intro i k
    have e2 := (IsLittleO.fun_sum fun m (_ : m ∈ Finset.univ) => small (ha0 m i) (ha m k)).add
      (IsLittleO.fun_sum fun m (_ : m ∈ Finset.univ) => small (hc0 m i) (hc m k))
    have e3 := ((Qo.of_O (h2.entry (Sum.inl i) (Sum.inl k))).add ((Qo.of_o e2).const_mul (-1))).const_mul (σ i)⁻¹
    refine e3.congr' (Eventually.of_forall fun x => ?_)
    have := (hσ i).ne'
    rw [te_ll]; field_simp; ring
  have q1 : ∀ i j, Qo l g δ fun x => σ i * T x (Sum.inl i) (Sum.inr j) -
      s j.val * (if h : j.val < bo then T x (Sum.inr ⟨j.val, h⟩) (Sum.inl i) else 0) := by
    intro i j
    have e2 := (IsLittleO.fun_sum fun m (_ : m ∈ Finset.univ) => small (ha0 m i) (hb m j)).add
      (IsLittleO.fun_sum fun m (_ : m ∈ Finset.univ) => small (hq0 m j) (hc m i))
    refine ((Qo.of_O (h2.entry (Sum.inl i) (Sum.inr j))).add ((Qo.of_o e2).const_mul (-1))).congr'
      (Eventually.of_forall fun x => ?_)
    rw [te_lr]; ring
  have q2 : ∀ k i, Qo l g δ fun x => σ i * T x (Sum.inr k) (Sum.inl i) -
      s k.val * (if h : k.val < bi then T x (Sum.inl i) (Sum.inr ⟨k.val, h⟩) else 0) := by
    intro k i
    have ha0' : ∀ m, (fun x => T x (Sum.inl i) (Sum.inl m) - Matrix.diagonal σ m i) =o[l] fun _ => (1:ℝ) := fun m => by
      have e : Matrix.diagonal σ m i = Matrix.diagonal σ i m := by
        by_cases him : i = m
        · rw [him]
        · rw [Matrix.diagonal_apply_ne _ him, Matrix.diagonal_apply_ne _ (Ne.symm him)]
      rw [e]; exact ha0 i m
    have e2 := (IsLittleO.fun_sum fun m (_ : m ∈ Finset.univ) => small (ha0' m) (hc k m)).add
      (IsLittleO.fun_sum fun m (_ : m ∈ Finset.univ) => small (hq0 k m) (hb i m))
    refine ((Qo.of_O (h1.entry (Sum.inr k) (Sum.inl i))).add ((Qo.of_o e2).const_mul (-1))).congr'
      (Eventually.of_forall fun x => ?_)
    rw [et_rl]; ring
  -- solve the linear system
  have solve : ∀ (i : Fin r) (j : ℕ) (hj : j < bi) (hk : j < bo),
      Qo l g δ (fun x => T x (Sum.inl i) (Sum.inr ⟨j, hj⟩)) ∧ Qo l g δ (fun x => T x (Sum.inr ⟨j, hk⟩) (Sum.inl i)) := by
    intro i j hj hk
    have e1 : Qo l g δ fun x => σ i * T x (Sum.inl i) (Sum.inr ⟨j, hj⟩) - s j * T x (Sum.inr ⟨j, hk⟩) (Sum.inl i) := by
      have := q1 i ⟨j, hj⟩; simpa only [dite_eq_left hk] using this
    have e2 : Qo l g δ fun x => σ i * T x (Sum.inr ⟨j, hk⟩) (Sum.inl i) - s j * T x (Sum.inl i) (Sum.inr ⟨j, hj⟩) := by
      have := q2 ⟨j, hk⟩ i; simpa only [dite_eq_left hj] using this
    have hσi := hσ i
    by_cases ht : s j = σ i
    · have hsl' : ∀ᶠ x in l, T x (Sum.inr ⟨j, hk⟩) (Sum.inl i) = -T x (Sum.inl i) (Sum.inr ⟨j, hj⟩) := by
        filter_upwards [hsl] with x hx
        have := hx i j ⟨hj, hk, ht⟩
        linarith
      have hbq : Qo l g δ (fun x => T x (Sum.inl i) (Sum.inr ⟨j, hj⟩)) := (e1.const_mul (2 * σ i)⁻¹).congr' (by
        filter_upwards [hsl'] with x hx
        rw [hx, ht]; field_simp; ring)
      exact ⟨hbq, (hbq.const_mul (-1)).congr' (by filter_upwards [hsl'] with x hx using by rw [hx]; ring)⟩
    · have hdet : σ i ^ 2 - s j ^ 2 ≠ 0 := by
        intro h0
        have : (σ i - s j) * (σ i + s j) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact ht (by linarith)
        · have := hs j; linarith
      constructor
      · refine (((e1.const_mul (σ i)).add (e2.const_mul (s j))).const_mul (σ i ^ 2 - s j ^ 2)⁻¹).congr'
          (Eventually.of_forall fun x => ?_)
        rw [eq_inv_mul_iff_mul_eq₀ hdet]; ring
      · refine (((e2.const_mul (σ i)).add (e1.const_mul (s j))).const_mul (σ i ^ 2 - s j ^ 2)⁻¹).congr'
          (Eventually.of_forall fun x => ?_)
        rw [eq_inv_mul_iff_mul_eq₀ hdet]; ring
  have qb : ∀ i j, Qo l g δ fun x => T x (Sum.inl i) (Sum.inr j) := by
    intro i j
    by_cases hj : j.val < bo
    · exact (solve i j.val j.2 hj).1
    · refine ((q1 i j).const_mul (σ i)⁻¹).congr' (Eventually.of_forall fun x => ?_)
      rw [dite_eq_right hj, mul_zero, sub_zero, inv_mul_cancel_left₀ (hσ i).ne']
  have qc : ∀ k i, Qo l g δ fun x => T x (Sum.inr k) (Sum.inl i) := by
    intro k i
    by_cases hk : k.val < bi
    · exact (solve i k.val hk k.2).2
    · refine ((q2 k i).const_mul (σ i)⁻¹).congr' (Eventually.of_forall fun x => ?_)
      rw [dite_eq_right hk, mul_zero, sub_zero, inv_mul_cancel_left₀ (hσ i).ne']
  refine Qo.absorb (δ := δ) (F := fun (z : (Fin r ⊕ Fin bo) × (Fin r ⊕ Fin bi)) x => fdev σ (T x) z.1 z.2) (fun z => ?_)
    (fun x => fn_nonneg _) (Eventually.of_forall fun x => fn_le_sum (fdev σ (T x)))
  obtain ⟨i | k, k' | j⟩ := z
  · exact (qa i k').congr' (Eventually.of_forall fun x => fdev_ll _ i k')
  · exact (qb i j).congr' (Eventually.of_forall fun x => fdev_lr _ i j)
  · exact (qc k k').congr' (Eventually.of_forall fun x => fdev_rl _ k k')
  · exact (Qo.of_O (isBigO_zero g l)).congr' (Eventually.of_forall fun x => fdev_rr _ k j)

end LinearFlow
