module

public import LinearFlow.Clock
public import DefinableGradient.Quantifiers
public import DefinableGradient.BoundedChoice
public import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A compositional calculus of definable functions

`DefinableGradient.OMinimal` works with subsets of `Point n`. Here definability is
transported to every space with finitely many real coordinates. All functions are total.
A function that is only defined on a definable set is extended by a junk value.
-/

@[expose] public section


open Set WithLp
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal

noncomputable section
namespace LinearFlow

/-- A type with a fixed global system of finitely many real coordinates. -/
class Coord (X : Type*) where
  dim : ℕ
  toPt : X ≃ Point dim

export Coord (toPt)

instance : Coord ℝ where
  dim := 1
  toPt :=
    { toFun := singletonCoord
      invFun := fun p => p 0
      left_inv := fun _ => rfl
      right_inv := fun p => by ext i; rw [Fin.fin_one_eq_zero i]; rfl }

instance (n : ℕ) : Coord (Point n) where
  dim := n
  toPt := Equiv.refl _

instance {X Y : Type*} [Coord X] [Coord Y] : Coord (X × Y) where
  dim := Coord.dim X + Coord.dim Y
  toPt :=
    { toFun := fun p => concatenate (toPt p.1) (toPt p.2)
      invFun := fun p => (toPt.symm (fstCoord _ _ p), toPt.symm (last _ _ p))
      left_inv := fun p => by simp [fstCoord_concat, last_concat]
      right_inv := fun p => by simp [split_coords] }

instance {X : Type*} [Coord X] (m : ℕ) : Coord (Fin m → X) where
  dim := m * Coord.dim X
  toPt :=
    { toFun := fun v => toLp 2 fun a => toPt (v (finProdFinEquiv.symm a).1) (finProdFinEquiv.symm a).2
      invFun := fun p i => toPt.symm (toLp 2 fun j => p (finProdFinEquiv (i, j)))
      left_inv := fun v => by
        funext i
        apply toPt.injective
        ext j
        simp
      right_inv := fun p => by
        ext a
        simp only [Equiv.apply_symm_apply, ofLp_toLp]
        exact congrArg p (finProdFinEquiv.apply_symm_apply a) }

variable (S : OMinimal)
variable {X Y Z : Type*} [Coord X] [Coord Y] [Coord Z]

/-- A definable predicate on a coordinate space. -/
def DefP (P : X → Prop) : Prop := S.DefSet {p : Point (Coord.dim X) | P (toPt.symm p)}

/-- A total definable function: its graph is definable. -/
@[fun_prop]
def Dfn (f : X → Y) : Prop := DefP S fun p : X × Y => p.2 = f p.1

variable {S}

/-! ### Predicates -/

theorem DefP.congr {P Q : X → Prop} (h : DefP S P) (e : ∀ x, P x ↔ Q x) : DefP S Q := by
  have : P = Q := funext fun x => propext (e x)
  exact this ▸ h

theorem DefP.and {P Q : X → Prop} (hp : DefP S P) (hq : DefP S Q) : DefP S fun x => P x ∧ Q x :=
  Test.conj hp hq

theorem DefP.not {P : X → Prop} (hp : DefP S P) : DefP S fun x => ¬ P x := Test.neg hp

theorem DefP.or {P Q : X → Prop} (hp : DefP S P) (hq : DefP S Q) : DefP S fun x => P x ∨ Q x :=
  Test.disj hp hq

theorem DefP.imp {P Q : X → Prop} (hp : DefP S P) (hq : DefP S Q) : DefP S fun x => P x → Q x :=
  (hp.not.or hq).congr fun x => by tauto

theorem DefP.iff {P Q : X → Prop} (hp : DefP S P) (hq : DefP S Q) : DefP S fun x => P x ↔ Q x :=
  ((hp.imp hq).and (hq.imp hp)).congr fun x => by tauto

theorem DefP.const (S : OMinimal) (c : Prop) : DefP S fun _ : X => c := by
  by_cases hc : c
  · exact (show DefP S fun _ : X => True from Test.true_test S _).congr fun _ => by simp [hc]
  · exact (show DefP S fun _ : X => ¬ True from (Test.true_test S _).neg).congr fun _ => by simp [hc]

theorem DefP.forall_fin {ι : Type*} [Finite ι] {P : ι → X → Prop} (h : ∀ i, DefP S (P i)) :
    DefP S fun x => ∀ i, P i x := Test.all _ h

theorem DefP.exists_fin {ι : Type*} [Finite ι] {P : ι → X → Prop} (h : ∀ i, DefP S (P i)) :
    DefP S fun x => ∃ i, P i x := Test.ex _ h

/-- Projection along a coordinate space. No positivity of dimensions is needed. -/
theorem DefP.exists {P : X → Y → Prop} (h : DefP S fun p : X × Y => P p.1 p.2) :
    DefP S fun x => ∃ y, P x y := by
  have hp := S.project (n := Coord.dim X) (m := Coord.dim Y) h
  unfold DefP
  convert hp using 1
  ext p
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨concatenate p (toPt y), ?_, fstCoord_concat _ _⟩
    show P (toPt.symm (fstCoord _ _ _)) (toPt.symm (last _ _ _))
    simpa [fstCoord_concat, last_concat] using hy
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, hq⟩

theorem DefP.forall {P : X → Y → Prop} (h : DefP S fun p : X × Y => P p.1 p.2) :
    DefP S fun x => ∀ y, P x y :=
  (DefP.exists (P := fun x y => ¬ P x y) h.not).not.congr fun x => by simp

/-! ### Polynomial maps -/

/-- Maps that are polynomial in the coordinates. -/
def PolyMap (g : X → Y) : Prop := Tuple fun p => toPt (g (toPt.symm p))

/-- Substitution of a polynomial map, in all dimensions. -/
theorem tuple_mem {k n : ℕ} {v : Point k → Point n} (hv : Tuple v) {A : Set (Point n)}
    (ha : S.DefSet A) : Test S fun x => v x ∈ A := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact S.all_zero _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases (S.defSet_zero A).mp ha with rfl | rfl
    · exact iff_test (Test.neg (Test.true_test S k)) (by simp)
    · exact iff_test (Test.true_test S k) (by simp)
  · exact hv.mem hk hn ha

theorem DefP.poly {P : Y → Prop} (h : DefP S P) {g : X → Y} (hg : PolyMap g) :
    DefP S fun x => P (g x) := by
  have := tuple_mem hg h
  refine iff_test this fun p => ?_
  show P (toPt.symm (toPt (g (toPt.symm p)))) ↔ _
  rw [Equiv.symm_apply_apply]

theorem PolyMap.dfn {g : X → Y} (hg : PolyMap g) : Dfn S g := by
  have h1 : Tuple fun p : Point (Coord.dim X + Coord.dim Y) => last (Coord.dim X) (Coord.dim Y) p :=
    second _ _
  have h2 : Tuple fun p : Point (Coord.dim X + Coord.dim Y) =>
      toPt (g (toPt.symm (fstCoord (Coord.dim X) (Coord.dim Y) p))) := hg.lift _
  refine iff_test (h1.eq h2 S) fun p => ?_
  show _ ↔ toPt.symm (last _ _ p) = g (toPt.symm (fstCoord _ _ p))
  rw [Equiv.symm_apply_eq]

theorem PolyMap.id : PolyMap fun x : X => x := by
  intro i
  simpa [PolyMap] using coord i

/-- Polynomial maps compose. -/
theorem PolyMap.comp {g : Y → Z} {f : X → Y} (hg : PolyMap g) (hf : PolyMap f) :
    PolyMap fun x => g (f x) := by
  intro i
  refine (congrArg Term (funext fun p => ?_)).mpr ((hg i).comp hf)
  show toPt (g (f (toPt.symm p))) i = toPt (g (toPt.symm (toPt (f (toPt.symm p))))) i
  rw [Equiv.symm_apply_apply]

theorem PolyMap.fst : PolyMap fun p : X × Y => p.1 := by
  intro i
  refine (congrArg Term (funext fun p => ?_)).mpr (first (Coord.dim X) (Coord.dim Y) i)
  show toPt (toPt.symm (fstCoord _ _ p)) i = _
  rw [Equiv.apply_symm_apply]

theorem PolyMap.snd : PolyMap fun p : X × Y => p.2 := by
  intro i
  refine (congrArg Term (funext fun p => ?_)).mpr (second (Coord.dim X) (Coord.dim Y) i)
  show toPt (toPt.symm (last _ _ p)) i = _
  rw [Equiv.apply_symm_apply]

theorem PolyMap.comp_fst {f : X → Z} (hf : PolyMap f) : PolyMap fun p : X × Y => f p.1 :=
  fun i => (hf i).lift (Coord.dim Y)

theorem PolyMap.prodMk {f : X → Y} {g : X → Z} (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap fun x => (f x, g x) := Tuple.cat hf hg

/-- Real-valued polynomial maps are exactly the polynomial terms. -/
theorem polyMap_real {f : X → ℝ} : PolyMap f ↔ Term fun p => f (toPt.symm p) :=
  ⟨fun h => h 0, fun h _ => h⟩

theorem PolyMap.apply {m : ℕ} (i : Fin m) : PolyMap fun v : Fin m → X => v i := by
  intro j
  refine (congrArg Term (funext fun p => ?_)).mpr
    (coord (k := m * Coord.dim X) (finProdFinEquiv (i, j)))
  show toPt (toPt.symm (toLp 2 fun j => p (finProdFinEquiv (i, j)))) j = _
  rw [Equiv.apply_symm_apply]

theorem PolyMap.pi {m : ℕ} {f : X → Fin m → Y} (h : ∀ i, PolyMap fun x => f x i) :
    PolyMap f := fun a => h (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2

theorem PolyMap.proj {n : ℕ} (i : Fin n) : PolyMap fun v : Point n => v i := fun _ => coord i

theorem PolyMap.point {n : ℕ} {f : X → Point n} (h : ∀ i, PolyMap fun x => f x i) :
    PolyMap f := fun i => h i 0

theorem PolyMap.const (c : Y) : PolyMap fun _ : X => c := fun _ => Formula.const _

theorem PolyMap.add {f g : X → ℝ} (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap fun x => f x + g x := polyMap_real.2 ((polyMap_real.1 hf).add (polyMap_real.1 hg))

theorem PolyMap.sub {f g : X → ℝ} (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap fun x => f x - g x := polyMap_real.2 ((polyMap_real.1 hf).sub (polyMap_real.1 hg))

theorem PolyMap.mul {f g : X → ℝ} (hf : PolyMap f) (hg : PolyMap g) :
    PolyMap fun x => f x * g x := polyMap_real.2 ((polyMap_real.1 hf).mul (polyMap_real.1 hg))

/-! ### Definable functions -/

theorem DefP.comp {P : Y → Prop} (hP : DefP S P) {f : X → Y} (hf : Dfn S f) :
    DefP S fun x => P (f x) := by
  have h : DefP S fun p : X × Y => p.2 = f p.1 ∧ P p.2 := DefP.and hf (hP.poly PolyMap.snd)
  exact (DefP.exists (P := fun x y => y = f x ∧ P y) h).congr fun x => by simp

@[fun_prop]
theorem Dfn.id : Dfn S fun x : X => x := PolyMap.id.dfn

@[fun_prop]
theorem Dfn.const (c : Y) : Dfn S fun _ : X => c := (PolyMap.const c).dfn

@[fun_prop]
theorem Dfn.comp {g : Y → Z} {f : X → Y} (hg : Dfn S g) (hf : Dfn S f) :
    Dfn S fun x => g (f x) := by
  have h1 : DefP S fun p : (X × Z) × Y => p.2 = f p.1.1 :=
    DefP.poly (g := fun p : (X × Z) × Y => (p.1.1, p.2)) hf
      ((PolyMap.comp_fst PolyMap.fst).prodMk PolyMap.snd)
  have h2 : DefP S fun p : (X × Z) × Y => p.1.2 = g p.2 :=
    DefP.poly (g := fun p : (X × Z) × Y => (p.2, p.1.2)) hg
      (PolyMap.snd.prodMk (PolyMap.comp_fst PolyMap.snd))
  exact (DefP.exists (P := fun (p : X × Z) y => y = f p.1 ∧ p.2 = g y) (h1.and h2)).congr
    fun p => by simp

@[fun_prop]
theorem Dfn.fst : Dfn S fun p : X × Y => p.1 := PolyMap.fst.dfn

@[fun_prop]
theorem Dfn.snd : Dfn S fun p : X × Y => p.2 := PolyMap.snd.dfn

@[fun_prop]
theorem Dfn.prodMk {f : X → Y} {g : X → Z} (hf : Dfn S f) (hg : Dfn S g) :
    Dfn S fun x => (f x, g x) := by
  have h1 : DefP S fun p : X × (Y × Z) => p.2.1 = f p.1 :=
    DefP.poly (g := fun p : X × (Y × Z) => (p.1, p.2.1)) hf
      (PolyMap.fst.prodMk (PolyMap.fst.comp PolyMap.snd))
  have h2 : DefP S fun p : X × (Y × Z) => p.2.2 = g p.1 :=
    DefP.poly (g := fun p : X × (Y × Z) => (p.1, p.2.2)) hg
      (PolyMap.fst.prodMk (PolyMap.snd.comp PolyMap.snd))
  exact (h1.and h2).congr fun p => by rw [Prod.ext_iff]

@[fun_prop]
theorem Dfn.pi {m : ℕ} {f : X → Fin m → Y} (h : ∀ i, Dfn S fun x => f x i) : Dfn S f := by
  have h1 : ∀ i, DefP S fun p : X × (Fin m → Y) => p.2 i = f p.1 i := fun i =>
    DefP.poly (g := fun p : X × (Fin m → Y) => (p.1, p.2 i)) (h i)
      (PolyMap.fst.prodMk ((PolyMap.apply i).comp PolyMap.snd))
  exact (DefP.forall_fin h1).congr fun p => funext_iff.symm

@[fun_prop]
theorem Dfn.apply {m : ℕ} (i : Fin m) : Dfn S fun v : Fin m → X => v i := (PolyMap.apply i).dfn

@[fun_prop]
theorem Dfn.ofLp {n : ℕ} : Dfn S fun v : Point n => v.ofLp :=
  Dfn.pi fun i => (PolyMap.proj i).dfn

@[fun_prop]
theorem Dfn.toLp {n : ℕ} : Dfn S fun v : Fin n → ℝ => (toLp 2 v : Point n) :=
  (PolyMap.point fun i => PolyMap.apply i).dfn

theorem Dfn.point {n : ℕ} {f : X → Point n} (h : ∀ i, Dfn S fun x => f x i) : Dfn S f :=
  Dfn.toLp.comp (Dfn.pi h)

/-! ### Arithmetic -/

section arith
variable {f g : X → ℝ}

theorem Dfn.of_poly₂ {h : ℝ × ℝ → ℝ} (hh : PolyMap h) (hf : Dfn S f) (hg : Dfn S g) :
    Dfn S fun x => h (f x, g x) := hh.dfn.comp (hf.prodMk hg)

@[fun_prop]
theorem Dfn.add (hf : Dfn S f) (hg : Dfn S g) : Dfn S fun x => f x + g x :=
  Dfn.of_poly₂ (h := fun p => p.1 + p.2) (PolyMap.fst.add PolyMap.snd) hf hg

@[fun_prop]
theorem Dfn.sub (hf : Dfn S f) (hg : Dfn S g) : Dfn S fun x => f x - g x :=
  Dfn.of_poly₂ (h := fun p => p.1 - p.2) (PolyMap.fst.sub PolyMap.snd) hf hg

@[fun_prop]
theorem Dfn.mul (hf : Dfn S f) (hg : Dfn S g) : Dfn S fun x => f x * g x :=
  Dfn.of_poly₂ (h := fun p => p.1 * p.2) (PolyMap.fst.mul PolyMap.snd) hf hg

@[fun_prop]
theorem Dfn.neg (hf : Dfn S f) : Dfn S fun x => - f x := by
  simpa using (Dfn.const (S := S) (X := X) (0 : ℝ)).sub hf

@[fun_prop]
theorem Dfn.pow (hf : Dfn S f) (k : ℕ) : Dfn S fun x => f x ^ k := by
  induction k with
  | zero => simpa using Dfn.const (S := S) (X := X) (1 : ℝ)
  | succ k ih => simpa [pow_succ] using ih.mul hf

theorem Dfn.sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (h : ∀ i ∈ s, Dfn S (f i)) :
    Dfn S fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Dfn.const (S := S) (X := X) (0 : ℝ)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

@[fun_prop]
theorem Dfn.fsum {ι : Type*} [Fintype ι] {f : ι → X → ℝ} (h : ∀ i, Dfn S (f i)) :
    Dfn S fun x => ∑ i, f i x := Dfn.sum _ fun i _ => h i

theorem Dfn.prod {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (h : ∀ i ∈ s, Dfn S (f i)) :
    Dfn S fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Dfn.const (S := S) (X := X) (1 : ℝ)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem DefP.lt (hf : Dfn S f) (hg : Dfn S g) : DefP S fun x => f x < g x := by
  have h : DefP S fun p : ℝ × ℝ => p.1 < p.2 :=
    (polyMap_real.1 (PolyMap.fst (X := ℝ) (Y := ℝ))).lt (polyMap_real.1 PolyMap.snd) S
  exact h.comp (hf.prodMk hg)

theorem DefP.le (hf : Dfn S f) (hg : Dfn S g) : DefP S fun x => f x ≤ g x :=
  (DefP.lt hg hf).not.congr fun _ => not_lt

/-- Equality of definable functions into any coordinate space. -/
theorem DefP.eq {f g : X → Y} (hf : Dfn S f) (hg : Dfn S g) : DefP S fun x => f x = g x :=
  DefP.comp (P := fun p : X × Y => p.2 = g p.1) hg (Dfn.id.prodMk hf)

/-- A function is definable as soon as some definable relation characterizes its graph. -/
theorem Dfn.of_graph {f : X → Y} {P : X × Y → Prop} (hP : DefP S P)
    (h : ∀ x y, P (x, y) ↔ y = f x) : Dfn S f := hP.congr fun p => h p.1 p.2

@[fun_prop]
theorem Dfn.inv (hf : Dfn S f) : Dfn S fun x => (f x)⁻¹ := by
  have h : Dfn S fun r : ℝ => r⁻¹ := by
    refine Dfn.of_graph (P := fun p : ℝ × ℝ => (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 ≠ 0 ∧ p.2 * p.1 = 1)) ?_ ?_
    · exact ((DefP.eq (by fun_prop) (by fun_prop)).and (DefP.eq (by fun_prop) (by fun_prop))).or
        ((DefP.eq (by fun_prop) (by fun_prop)).not.and (DefP.eq (by fun_prop) (by fun_prop)))
    · intro x y
      by_cases hx : x = 0
      · simp [hx]
      · simp only [hx, false_and, false_or, ne_eq, not_false_eq_true, true_and]
        exact mul_eq_one_iff_eq_inv₀ hx
  exact h.comp hf

@[fun_prop]
theorem Dfn.div (hf : Dfn S f) (hg : Dfn S g) : Dfn S fun x => f x / g x := by
  simpa [div_eq_mul_inv] using hf.mul hg.inv

/-- Definition by cases. -/
theorem Dfn.ite {P : X → Prop} [DecidablePred P] (hP : DefP S P) {f g : X → Y}
    (hf : Dfn S f) (hg : Dfn S g) : Dfn S fun x => if P x then f x else g x := by
  refine Dfn.of_graph (P := fun p : X × Y => (P p.1 ∧ p.2 = f p.1) ∨ (¬ P p.1 ∧ p.2 = g p.1)) ?_ ?_
  · exact ((hP.comp Dfn.fst).and (DefP.eq Dfn.snd (hf.comp Dfn.fst))).or
      ((hP.comp Dfn.fst).not.and (DefP.eq Dfn.snd (hg.comp Dfn.fst)))
  · intro x y
    by_cases h : P x <;> simp [h]

@[fun_prop]
theorem Dfn.max (hf : Dfn S f) (hg : Dfn S g) : Dfn S fun x => max (f x) (g x) := by
  classical
  simpa [max_def] using Dfn.ite (DefP.le hf hg) hg hf

@[fun_prop]
theorem Dfn.min (hf : Dfn S f) (hg : Dfn S g) : Dfn S fun x => min (f x) (g x) := by
  classical
  simpa [min_def] using Dfn.ite (DefP.le hf hg) hf hg

@[fun_prop]
theorem Dfn.abs (hf : Dfn S f) : Dfn S fun x => |f x| := by
  simpa [abs_eq_max_neg] using hf.max hf.neg

@[fun_prop]
theorem Dfn.sqrt (hf : Dfn S f) : Dfn S fun x => √(f x) := by
  have h : Dfn S fun r : ℝ => √r := by
    refine Dfn.of_graph
      (P := fun p : ℝ × ℝ => (p.1 ≤ 0 ∧ p.2 = 0) ∨ (0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 * p.2 = p.1)) ?_ ?_
    · exact ((DefP.le (by fun_prop) (by fun_prop)).and (DefP.eq (by fun_prop) (by fun_prop))).or
        ((DefP.lt (by fun_prop) (by fun_prop)).and
          ((DefP.le (by fun_prop) (by fun_prop)).and (DefP.eq (by fun_prop) (by fun_prop))))
    · intro x y
      rcases le_or_gt x 0 with hx | hx
      · simp [Real.sqrt_eq_zero_of_nonpos hx, hx, not_lt.2 hx]
      · simp only [not_le.2 hx, false_and, hx, true_and, false_or]
        constructor
        · rintro ⟨h0, h1⟩
          exact ((Real.sqrt_eq_iff_mul_self_eq hx.le h0).2 h1.symm).symm
        · rintro rfl
          exact ⟨Real.sqrt_nonneg _, Real.mul_self_sqrt hx.le⟩
  exact h.comp hf

end arith

/-! ### Vectors -/

section vec
variable {n : ℕ} {f g : X → Point n}

@[fun_prop]
theorem Dfn.coordinate (hf : Dfn S f) (i : Fin n) : Dfn S fun x => f x i :=
  (Dfn.apply i).comp (Dfn.ofLp.comp hf)

@[fun_prop]
theorem Dfn.vadd (hf : Dfn S f) (hg : Dfn S g) : Dfn S fun x => f x + g x :=
  Dfn.point fun i => by simpa using (hf.coordinate i).add (hg.coordinate i)

@[fun_prop]
theorem Dfn.vsub (hf : Dfn S f) (hg : Dfn S g) : Dfn S fun x => f x - g x :=
  Dfn.point fun i => by simpa using (hf.coordinate i).sub (hg.coordinate i)

@[fun_prop]
theorem Dfn.vneg (hf : Dfn S f) : Dfn S fun x => - f x :=
  Dfn.point fun i => by simpa using (hf.coordinate i).neg

@[fun_prop]
theorem Dfn.smul {c : X → ℝ} (hc : Dfn S c) (hf : Dfn S f) : Dfn S fun x => c x • f x :=
  Dfn.point fun i => by simpa using hc.mul (hf.coordinate i)

@[fun_prop]
theorem Dfn.norm (hf : Dfn S f) : Dfn S fun x => ‖f x‖ := by
  simp only [vector_norm_eq]
  exact (Dfn.fsum fun i => (hf.coordinate i).pow 2).sqrt

@[fun_prop]
theorem Dfn.inner (hf : Dfn S f) (hg : Dfn S g) : Dfn S fun x => inner ℝ (f x) (g x) := by
  simp only [PiLp.inner_apply]
  exact Dfn.fsum fun i => by simpa using (hg.coordinate i).mul (hf.coordinate i)

end vec

end LinearFlow
