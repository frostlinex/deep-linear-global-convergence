module

public import LinearFlow.Def.Choice
public import LinearFlow.Spectral.Weyl

/-!
# A definable orthonormal eigenframe

For a definable family of symmetric operators there is an ordered orthonormal eigenframe
that depends definably on the parameter (Section 2.1, after Proposition 2.1).
-/

@[expose] public section


open Set WithLp Filter Topology
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

set_option linter.unusedVariables false

variable {n : ℕ} {S : OMinimal} {X : Type*} [Coord X]

/-- First-order description of an ordered orthonormal eigenframe. -/
def FrameRel (T : Point n →L[ℝ] Point n) (R : Fin n → Point n) : Prop :=
  (∀ a b, ⟪R a, R b⟫ = if a = b then 1 else 0) ∧
  (∀ a, T (R a) = ⟪R a, T (R a)⟫ • R a) ∧
  (∀ a b, a ≤ b → ⟪R b, T (R b)⟫ ≤ ⟪R a, T (R a)⟫)

theorem frameRel_iff {T : Point n →L[ℝ] Point n} {R : Fin n → Point n} :
    FrameRel T R ↔ IsEigenframe T R (fun a => ⟪R a, T (R a)⟫) :=
  ⟨fun h => ⟨orthonormal_iff_ite.2 h.1, h.2.1, fun a b hab => h.2.2 a b hab⟩,
   fun h => ⟨orthonormal_iff_ite.1 h.1, h.2, fun a b hab => h.3 hab⟩⟩

theorem IsEigenframe.frameRel {T : Point n →L[ℝ] Point n} {R : Fin n → Point n} {c : Fin n → ℝ}
    (h : IsEigenframe T R c) : FrameRel T R := by
  have hc : c = fun a => ⟪R a, T (R a)⟫ := by
    funext a
    rw [h.apply, inner_smul_right, real_inner_self_eq_norm_sq, h.orthonormal.1 a]
    simp
  exact frameRel_iff.2 (hc ▸ h)

theorem isCompact_frameRel (T : Point n →L[ℝ] Point n) :
    IsCompact {w : Point (Coord.dim (Fin n → Point n)) | FrameRel T (toPt.symm w)} := by
  have hcont : ∀ a : Fin n, Continuous fun w : Point (Coord.dim (Fin n → Point n)) =>
      ((toPt.symm w : Fin n → Point n) a) := by
    intro a
    show Continuous fun w : Point (n * n) => (toLp 2 fun j => w (finProdFinEquiv (a, j)) : Point n)
    fun_prop
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : ∀ a b, IsClosed {w : Point (Coord.dim (Fin n → Point n)) |
        ⟪(toPt.symm w : Fin n → Point n) a, (toPt.symm w : Fin n → Point n) b⟫ =
          if a = b then (1:ℝ) else 0} := fun a b =>
      isClosed_eq ((hcont a).inner (hcont b)) continuous_const
    have hT : ∀ a, Continuous fun w : Point (Coord.dim (Fin n → Point n)) =>
        ⟪(toPt.symm w : Fin n → Point n) a, T ((toPt.symm w : Fin n → Point n) a)⟫ := fun a =>
      (hcont a).inner (T.continuous.comp (hcont a))
    have h2 : ∀ a, IsClosed {w : Point (Coord.dim (Fin n → Point n)) |
        T ((toPt.symm w : Fin n → Point n) a) =
          ⟪(toPt.symm w : Fin n → Point n) a, T ((toPt.symm w : Fin n → Point n) a)⟫ •
            (toPt.symm w : Fin n → Point n) a} := fun a =>
      isClosed_eq (T.continuous.comp (hcont a)) ((hT a).smul (hcont a))
    have h3 : ∀ a b, IsClosed {w : Point (Coord.dim (Fin n → Point n)) | a ≤ b →
        ⟪(toPt.symm w : Fin n → Point n) b, T ((toPt.symm w : Fin n → Point n) b)⟫ ≤
        ⟪(toPt.symm w : Fin n → Point n) a, T ((toPt.symm w : Fin n → Point n) a)⟫} := fun a b => by
      by_cases hab : a ≤ b
      · simpa [hab] using isClosed_le (hT b) (hT a)
      · simp [hab]
    have : {w : Point (Coord.dim (Fin n → Point n)) | FrameRel T (toPt.symm w)} =
        (⋂ a, ⋂ b, {w | ⟪(toPt.symm w : Fin n → Point n) a, (toPt.symm w : Fin n → Point n) b⟫ =
          if a = b then (1:ℝ) else 0}) ∩ ((⋂ a, {w | T ((toPt.symm w : Fin n → Point n) a) =
          ⟪(toPt.symm w : Fin n → Point n) a, T ((toPt.symm w : Fin n → Point n) a)⟫ •
            (toPt.symm w : Fin n → Point n) a}) ∩ (⋂ a, ⋂ b, {w | a ≤ b →
        ⟪(toPt.symm w : Fin n → Point n) b, T ((toPt.symm w : Fin n → Point n) b)⟫ ≤
        ⟪(toPt.symm w : Fin n → Point n) a, T ((toPt.symm w : Fin n → Point n) a)⟫})) := by
      ext w
      simp [FrameRel]
    rw [this]
    exact (isClosed_iInter fun a => isClosed_iInter fun b => h1 a b).inter
      ((isClosed_iInter h2).inter (isClosed_iInter fun a => isClosed_iInter fun b => h3 a b))
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨√(∑ _k : Fin (Coord.dim (Fin n → Point n)), (1:ℝ)), fun w hw => ?_⟩
    rw [vector_norm_eq]
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : ‖(toPt.symm w : Fin n → Point n) (finProdFinEquiv.symm k).1‖ = 1 :=
      (frameRel_iff.1 hw).orthonormal.1 _
    have h2 : |(toPt.symm w : Fin n → Point n) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2| ≤ 1 := by
      rw [← h1]; exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ _)
    have h3 : (toPt.symm w : Fin n → Point n) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 =
        w k := congrArg w (finProdFinEquiv.apply_symm_apply k)
    rw [h3] at h2
    calc w k ^ 2 = |w k| ^ 2 := (sq_abs _).symm
      _ ≤ 1 := by nlinarith [abs_nonneg (w k)]

theorem defP_frameRel {T : X → Point n →L[ℝ] Point n}
    (hT : Dfn S fun y : X × Point n => T y.1 y.2) :
    DefP S fun p : X × (Fin n → Point n) => FrameRel (T p.1) p.2 := by
  have hTa : ∀ a, Dfn S fun p : X × (Fin n → Point n) => T p.1 (p.2 a) := fun a =>
    hT.comp (f := fun p : X × (Fin n → Point n) => (p.1, p.2 a)) (by fun_prop)
  have hq : ∀ a, Dfn S fun p : X × (Fin n → Point n) => ⟪p.2 a, T p.1 (p.2 a)⟫ := fun a =>
    Dfn.inner (by fun_prop) (hTa a)
  refine DefP.and ?_ (DefP.and ?_ ?_)
  · exact DefP.forall_fin fun a => DefP.forall_fin fun b => DefP.eq (by fun_prop) (Dfn.const _)
  · exact DefP.forall_fin fun a => DefP.eq (hTa a) ((hq a).smul (by fun_prop))
  · exact DefP.forall_fin fun a => DefP.forall_fin fun b =>
      DefP.imp (DefP.const S _) (DefP.le (hq b) (hq a))

/-- **Definable eigenframe.** A definable family of operators has a definable ordered
orthonormal eigenframe wherever the operator is symmetric. -/
theorem exists_dfn_eigenframe {T : X → Point n →L[ℝ] Point n}
    (hT : Dfn S fun y : X × Point n => T y.1 y.2) :
    ∃ R : X → Fin n → Point n, Dfn S R ∧
      (∀ a, Dfn S fun x => ⟪R x a, T x (R x a)⟫) ∧
      ∀ x, (T x : Point n →ₗ[ℝ] Point n).IsSymmetric →
        IsEigenframe (T x) (R x) (ordEig (T x)) ∧
        ∀ a, ⟪R x a, T x (R x a)⟫ = ordEig (T x) a := by
  obtain ⟨R, hR, h⟩ := exists_dfn_selection (P := fun x R => FrameRel (T x) R)
    (defP_frameRel hT) (fun x => isCompact_frameRel (T x))
  refine ⟨R, hR, fun a => ?_, fun x hx => ?_⟩
  · have hRa : Dfn S fun x => R x a := (Dfn.apply a).comp hR
    exact hRa.inner (hT.comp (f := fun x => (x, R x a)) (Dfn.id.prodMk hRa))
  · obtain ⟨Q, hQ⟩ := exists_isEigenframe hx
    have h1 := frameRel_iff.1 (h x ⟨Q, hQ.frameRel⟩)
    have h2 := h1.eq_ordEig
    exact ⟨h2 ▸ h1, fun a => congrFun h2 a⟩

end LinearFlow
