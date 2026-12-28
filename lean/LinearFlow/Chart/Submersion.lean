module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Completing an analytic submersion to a chart

An analytic map with surjective derivative at a point is the first component of a system of real
analytic coordinates near this point. The remaining coordinates are the passive ones of Lemma 8.1.
-/

@[expose] public section


open Set Filter Topology

noncomputable section
namespace LinearFlow

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An analytic map with invertible derivative is a chart, analytic in both directions, on some open
set inside a given neighbourhood. -/
theorem exists_analytic_chart [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {H : E → G} {x : E} (hH : AnalyticAt ℝ H x) (hbij : Function.Bijective (fderiv ℝ H x)) {s : Set E}
    (hs : s ∈ 𝓝 x) :
    ∃ Ψ : OpenPartialHomeomorph E G, x ∈ Ψ.source ∧ Ψ.source ⊆ s ∧ (∀ y ∈ Ψ.source, AnalyticAt ℝ Ψ y) ∧
      (∀ z ∈ Ψ.target, AnalyticAt ℝ Ψ.symm z) ∧ ∀ y, Ψ y = H y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
  let i : E ≃L[ℝ] G := (LinearEquiv.ofBijective (fderiv ℝ H x : E →ₗ[ℝ] G) hbij).toContinuousLinearEquiv
  have hi : (i : E →L[ℝ] G) = fderiv ℝ H x := by ext v; rfl
  have hstrict : HasStrictFDerivAt H (i : E →L[ℝ] G) x := by rw [hi]; exact hH.hasStrictFDerivAt
  let R := hstrict.toOpenPartialHomeomorph H
  have hRx : x ∈ R.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hRH : ∀ y, R y = H y := fun y => rfl
  -- the inverse is analytic at the image of `x`
  have hsymm : AnalyticAt ℝ R.symm (R x) := by
    obtain ⟨p, hp⟩ := hH
    have h1 : HasFPowerSeriesAt R p x := hp
    refine (R.hasFPowerSeriesAt_symm (i := i) hRx h1 ?_).analyticAt
    rw [hi, hp.fderiv_eq]; simp
  let U : Set E := interior s ∩ {y | AnalyticAt ℝ H y} ∩ (R.source ∩ R ⁻¹' {z | AnalyticAt ℝ R.symm z})
  have hU : IsOpen U := (isOpen_interior.inter (isOpen_analyticAt ℝ H)).inter
    (R.isOpen_inter_preimage (isOpen_analyticAt ℝ R.symm))
  have hxU : x ∈ U := ⟨⟨mem_interior_iff_mem_nhds.2 hs, hH⟩, hRx, hsymm⟩
  refine ⟨R.restrOpen U hU, ⟨hRx, hxU⟩, fun y hy => interior_subset hy.2.1.1, fun y hy => hy.2.1.2, ?_, fun y => rfl⟩
  rintro z ⟨hz, hzU⟩
  have h1 : AnalyticAt ℝ R.symm (R (R.symm z)) := hzU.2.2
  rwa [R.right_inv hz] at h1

/-- **Passive coordinates.** An analytic map with surjective derivative at `x` is the first component of a
chart, analytic in both directions, on some open set inside a given neighbourhood of `x`. -/
theorem exists_chart_of_submersion {H : E → F} {x : E} (hH : AnalyticAt ℝ H x)
    (hsurj : Function.Surjective (fderiv ℝ H x)) {s : Set E} (hs : s ∈ 𝓝 x) :
    ∃ (k : ℕ) (Ψ : OpenPartialHomeomorph E (F × EuclideanSpace ℝ (Fin k))), x ∈ Ψ.source ∧ Ψ.source ⊆ s ∧
      (∀ y ∈ Ψ.source, AnalyticAt ℝ Ψ y) ∧ (∀ z ∈ Ψ.target, AnalyticAt ℝ Ψ.symm z) ∧ ∀ y, (Ψ y).1 = H y := by
  let K : Submodule ℝ E := LinearMap.ker (fderiv ℝ H x : E →ₗ[ℝ] F)
  let e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ K)) := (stdOrthonormalBasis ℝ K).repr
  let P : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ K)) :=
    (e.toContinuousLinearEquiv : K →L[ℝ] _).comp K.orthogonalProjectionOnto
  have hd : HasFDerivAt (fun y => (H y, P y)) ((fderiv ℝ H x).prod P) x :=
    hH.differentiableAt.hasFDerivAt.prodMk P.hasFDerivAt
  have hPK : ∀ v : K, P v = e v := fun v => by
    show e (K.orthogonalProjectionOnto v) = e v
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hbij : Function.Bijective (fderiv ℝ (fun y => (H y, P y)) x) := by
    rw [hd.fderiv]
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 : fderiv ℝ H x v = 0 := congrArg Prod.fst hv
      have h2 : P v = 0 := congrArg Prod.snd hv
      have h3 := hPK ⟨v, h1⟩
      rw [show ((⟨v, h1⟩ : K) : E) = v from rfl, h2] at h3
      have h4 : (⟨v, h1⟩ : K) = 0 := e.injective (by rw [← h3, map_zero])
      exact congrArg Subtype.val h4
    · rintro ⟨a, b⟩
      obtain ⟨v, hv⟩ := hsurj a
      let u : K := e.symm (b - P v)
      refine ⟨v + u, Prod.ext ?_ ?_⟩
      · show fderiv ℝ H x (v + u) = a
        have hu : fderiv ℝ H x (u : E) = 0 := u.2
        rw [map_add, hv, hu, add_zero]
      · show P (v + u) = b
        rw [map_add, hPK, e.apply_symm_apply]; abel
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_analytic_chart (hH.prod (P.analyticAt x)) hbij hs
  exact ⟨_, Ψ, h1, h2, h3, h4, fun y => by rw [h5]⟩

end LinearFlow
