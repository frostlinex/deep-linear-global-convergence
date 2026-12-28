module

public import LinearFlow.Def.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Derivatives of definable functions, and the bridge to partial definable maps
-/

@[expose] public section


open Set WithLp Filter Topology
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal

noncomputable section
namespace LinearFlow

variable {S : OMinimal}
variable {X Y Z : Type*} [Coord X] [Coord Y] [Coord Z]

/-- The ε-δ form of differentiability of a scalar function at `0`. -/
theorem hasDerivAt_zero_iff {g : ℝ → ℝ} {l : ℝ} :
    HasDerivAt g l 0 ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      |g t - g 0 - t * l| ≤ ε * |t| := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  refine forall_congr' fun ε => forall_congr' fun hε => ?_
  rw [Metric.eventually_nhds_iff]
  simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.dist_eq]

/-- The derivative at `0` of a definable family of functions is a definable relation. -/
theorem DefP.hasDerivAt {G : X → ℝ → ℝ} (hG : Dfn S fun p : X × ℝ => G p.1 p.2) :
    DefP S fun p : X × ℝ => HasDerivAt (G p.1) p.2 0 := by
  refine DefP.congr (P := fun p : X × ℝ => ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      |G p.1 t - G p.1 0 - t * p.2| ≤ ε * |t|) ?_ fun p => hasDerivAt_zero_iff.symm
  refine DefP.forall (DefP.imp (DefP.lt (by fun_prop) (by fun_prop)) ?_)
  refine DefP.exists (DefP.and (DefP.lt (by fun_prop) (by fun_prop)) ?_)
  refine DefP.forall (DefP.imp (DefP.lt (by fun_prop) (by fun_prop)) ?_)
  have h1 : Dfn S fun p : (((X × ℝ) × ℝ) × ℝ) × ℝ => G p.1.1.1.1 p.2 :=
    hG.comp (f := fun p : (((X × ℝ) × ℝ) × ℝ) × ℝ => (p.1.1.1.1, p.2)) (by fun_prop)
  have h2 : Dfn S fun p : (((X × ℝ) × ℝ) × ℝ) × ℝ => G p.1.1.1.1 0 :=
    hG.comp (f := fun p : (((X × ℝ) × ℝ) × ℝ) × ℝ => (p.1.1.1.1, (0:ℝ))) (by fun_prop)
  exact DefP.le (by fun_prop) (by fun_prop)

/-- The derivative at `0` of a definable family is a definable function of the parameter. -/
theorem Dfn.deriv_zero {G : X → ℝ → ℝ} (hG : Dfn S fun p : X × ℝ => G p.1 p.2) :
    Dfn S fun x => deriv (G x) 0 := by
  have h := DefP.hasDerivAt hG
  refine Dfn.of_graph (P := fun p : X × ℝ => HasDerivAt (G p.1) p.2 0 ∨
    ((¬ ∃ l : ℝ, HasDerivAt (G p.1) l 0) ∧ p.2 = 0)) ?_ ?_
  · refine h.or (DefP.and (DefP.not (DefP.exists ?_)) (DefP.eq (by fun_prop) (by fun_prop)))
    exact h.comp (f := fun p : (X × ℝ) × ℝ => (p.1.1, p.2)) (by fun_prop)
  · intro x y
    by_cases hd : DifferentiableAt ℝ (G x) 0
    · have h1 : ∃ l : ℝ, HasDerivAt (G x) l 0 := ⟨_, hd.hasDerivAt⟩
      simp only [h1, not_true_eq_false, false_and, or_false]
      exact ⟨fun h => h.deriv.symm, fun h => h ▸ hd.hasDerivAt⟩
    · have h1 : ¬ ∃ l : ℝ, HasDerivAt (G x) l 0 := fun ⟨l, hl⟩ => hd hl.differentiableAt
      have h2 : ¬ HasDerivAt (G x) y 0 := fun h => h1 ⟨_, h⟩
      simp [h1, h2, deriv_zero_of_not_differentiableAt hd]

/-- The derivative at any definable base point. -/
theorem Dfn.deriv {G : X → ℝ → ℝ} (hG : Dfn S fun p : X × ℝ => G p.1 p.2) {c : X → ℝ}
    (hc : Dfn S c) : Dfn S fun x => deriv (G x) (c x) := by
  have h : Dfn S fun x => _root_.deriv (fun t => G x (c x + t)) 0 := by
    apply Dfn.deriv_zero (G := fun x t => G x (c x + t))
    exact hG.comp (f := fun p : X × ℝ => (p.1, c p.1 + p.2)) (by fun_prop)
  refine (congrArg (Dfn S) (funext fun x => ?_)).mpr h
  rw [deriv_comp_const_add]
  simp

/-! ### Partial definable maps -/

theorem defP_mem {n : ℕ} {A : Set (Point n)} : DefP S (fun x => x ∈ A) ↔ S.DefSet A := Iff.rfl

theorem defP_graph {n m : ℕ} {U : Set (Point n)} {f : Point n → Point m} :
    S.DefMap U f ↔ DefP S fun p : Point n × Point m => p.1 ∈ U ∧ p.2 = f p.1 := by
  unfold OMinimal.DefMap DefP
  refine iff_of_eq (congrArg S.DefSet ?_)
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    show fstCoord n m _ ∈ U ∧ last n m _ = f (fstCoord n m _)
    rw [fstCoord_concat, last_concat]
    exact ⟨hx, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fstCoord n m z, h1, ?_⟩
    have h2' : last n m z = f (fstCoord n m z) := h2
    show concatenate _ (f (fstCoord n m z)) = z
    rw [← h2', split_coords]

/-- A total definable map restricts to every definable set. -/
theorem Dfn.defMap {n m : ℕ} {f : Point n → Point m} (hf : Dfn S f) {U : Set (Point n)}
    (hU : S.DefSet U) : S.DefMap U f :=
  defP_graph.2 (DefP.and (DefP.comp (P := fun x => x ∈ U) hU Dfn.fst) hf)

/-- Extend a partial definable map by zero. -/
theorem dfn_indicator {n m : ℕ} {f : Point n → Point m} {U : Set (Point n)}
    (hf : S.DefMap U f) : Dfn S (U.indicator f) := by
  classical
  have hU : S.DefSet U := S.domain hf
  refine Dfn.of_graph (P := fun p : Point n × Point m => (p.1 ∈ U ∧ p.2 = f p.1) ∨
    (p.1 ∉ U ∧ p.2 = 0)) ?_ ?_
  · exact (defP_graph.1 hf).or ((DefP.comp (P := fun x => x ∈ U) hU Dfn.fst).not.and
      (DefP.eq Dfn.snd (Dfn.const 0)))
  · intro x y
    by_cases h : x ∈ U <;> simp [h, Set.indicator]

theorem dfn_indicator_scalar {n : ℕ} {f : Point n → ℝ} {U : Set (Point n)}
    (hf : S.DefScalar U f) : Dfn S (U.indicator f) := by
  have h := dfn_indicator hf
  refine (congrArg (Dfn S) (funext fun x => ?_)).mpr (h.coordinate 0)
  by_cases hx : x ∈ U <;> simp [hx, singletonCoord]

theorem Dfn.defScalar {n : ℕ} {f : Point n → ℝ} (hf : Dfn S f) {U : Set (Point n)}
    (hU : S.DefSet U) : S.DefScalar U f :=
  Dfn.defMap (f := singletonCoord ∘ f) (Dfn.point fun _ => hf) hU

end LinearFlow
