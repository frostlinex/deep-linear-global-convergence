module

public import LinearFlow.Def.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lemma 3.1

`ControlledPaths S` is the statement of Lemma 3.1 of the paper for the o-minimal structure
`S`, with a finite cover in place of a finite partition. The comparison theorem uses only the cover.
The paper derives the lemma from Valette's theorem on Lipschitz cells with parameters. It is proved
in `Geometry/Lemma31.lean` for every o-minimal structure, without that theorem.
-/

@[expose] public section


open Set WithLp Filter Topology MeasureTheory
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal
open scoped NNReal

noncomputable section
namespace LinearFlow

/-- **Lemma 3.1 (controlled paths).** Let `D ⊆ ℝᵖ × ℝʲ` be definable and `δ > 0`. Then `D` is a
finite union of definable pieces such that any two points `x₀, x₁` in the fibre
of one piece over one parameter `e` are joined, inside this fibre, by a Lipschitz path `π`
with `|π'(τ) - (x₁ - x₀)| ≤ δ |x₁ - x₀|` for almost every `τ ∈ [0,1]`. -/
def ControlledPaths (S : OMinimal) : Prop :=
  ∀ (p j : ℕ) (D : Set (Point (p + j))), S.DefSet D → ∀ δ : ℝ, 0 < δ →
    ∃ 𝒜 : Set (Set (Point (p + j))), 𝒜.Finite ∧ (∀ A ∈ 𝒜, S.DefSet A) ∧
      ⋃₀ 𝒜 = D ∧
      ∀ A ∈ 𝒜, ∀ (e : Point p) (x₀ x₁ : Point j), concatenate e x₀ ∈ A → concatenate e x₁ ∈ A →
        ∃ π : ℝ → Point j, (∃ K : ℝ≥0, LipschitzOnWith K π (Icc 0 1)) ∧
          π 0 = x₀ ∧ π 1 = x₁ ∧ (∀ τ ∈ Icc (0:ℝ) 1, concatenate e (π τ) ∈ A) ∧
          ∀ᵐ τ : ℝ, τ ∈ Icc (0:ℝ) 1 →
            ∃ v, HasDerivAt π v τ ∧ ‖v - (x₁ - x₀)‖ ≤ δ * ‖x₁ - x₀‖

/-- The first and the last block of coordinates as linear maps. -/
def fstL (a b : ℕ) : Point (a + b) →L[ℝ] Point a :=
  LinearMap.toContinuousLinearMap
    { toFun := fstCoord a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

def lastL (a b : ℕ) : Point (a + b) →L[ℝ] Point b :=
  LinearMap.toContinuousLinearMap
    { toFun := last a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem norm_sq_split {a b : ℕ} (v : Point (a + b)) :
    ‖v‖ ^ 2 = ‖fstL a b v‖ ^ 2 + ‖lastL a b v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add]
  rfl

theorem norm_fstL_le {a b : ℕ} (v : Point (a + b)) : ‖fstL a b v‖ ≤ ‖v‖ := by
  have := norm_sq_split v
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖lastL a b v‖]) (norm_nonneg _)

theorem norm_lastL_le {a b : ℕ} (v : Point (a + b)) : ‖lastL a b v‖ ≤ ‖v‖ := by
  have := norm_sq_split v
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖fstL a b v‖]) (norm_nonneg _)

theorem norm_le_split {a b : ℕ} (v : Point (a + b)) : ‖v‖ ≤ ‖fstL a b v‖ + ‖lastL a b v‖ := by
  have h := norm_sq_split v
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [mul_nonneg (norm_nonneg (fstL a b v)) (norm_nonneg (lastL a b v))]

/-- Lemma 3.1 for a definable family of subsets of `ℝⁿ × ℝⁿ`, in terms of the two components
of the path. -/
theorem ControlledPaths.pair {S : OMinimal} (h : ControlledPaths S) {X : Type*} [Coord X] {n : ℕ}
    {P : X × (Point n × Point n) → Prop} (hP : DefP S P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℕ) (Q : Fin K → X × (Point n × Point n) → Prop), (∀ k, DefP S (Q k)) ∧
      (∀ z, P z ↔ ∃ k, Q k z) ∧
      ∀ k e z₀ z₁, Q k (e, z₀) → Q k (e, z₁) → ∃ (px py : ℝ → Point n) (L : ℝ≥0),
        LipschitzOnWith L px (Icc 0 1) ∧ LipschitzOnWith L py (Icc 0 1) ∧
        px 0 = z₀.1 ∧ px 1 = z₁.1 ∧ py 0 = z₀.2 ∧ py 1 = z₁.2 ∧
        (∀ τ ∈ Icc (0:ℝ) 1, Q k (e, (px τ, py τ))) ∧
        ∀ᵐ τ : ℝ, τ ∈ Icc (0:ℝ) 1 → ∃ vx vy, HasDerivAt px vx τ ∧ HasDerivAt py vy τ ∧
          ‖vx - (z₁.1 - z₀.1)‖ ≤ δ * (‖z₁.1 - z₀.1‖ + ‖z₁.2 - z₀.2‖) ∧
          ‖vy - (z₁.2 - z₀.2)‖ ≤ δ * (‖z₁.1 - z₀.1‖ + ‖z₁.2 - z₀.2‖) := by
  let D : Set (Point (Coord.dim X + (n + n))) := {p | P (toPt.symm p : X × (Point n × Point n))}
  obtain ⟨𝒜, hfin, hdef, hun, hpath⟩ := h (Coord.dim X) (n + n) D hP δ hδ
  have : Finite 𝒜 := hfin
  obtain ⟨K, ⟨ek⟩⟩ := Finite.exists_equiv_fin 𝒜
  let cat : X × (Point n × Point n) → Point (Coord.dim X + (n + n)) := fun z =>
    concatenate (toPt z.1) (concatenate z.2.1 z.2.2)
  have hcat : ∀ z, cat z = toPt z := fun z => rfl
  refine ⟨K, fun k z => cat z ∈ (ek.symm k).1, fun k => ?_, fun z => ?_, ?_⟩
  · have h1 := hdef _ (ek.symm k).2
    refine iff_test h1 fun p => ?_
    show p ∈ (ek.symm k).1 ↔ toPt (toPt.symm p : X × (Point n × Point n)) ∈ (ek.symm k).1
    rw [Equiv.apply_symm_apply]
  · have h1 : P z ↔ cat z ∈ D := by
      show _ ↔ P (toPt.symm (toPt z))
      rw [Equiv.symm_apply_apply]
    rw [h1, ← hun]
    constructor
    · rintro ⟨A, hA, hz⟩
      exact ⟨ek ⟨A, hA⟩, by
        show cat z ∈ (ek.symm (ek ⟨A, hA⟩)).1
        rw [Equiv.symm_apply_apply]; exact hz⟩
    · rintro ⟨k, hk⟩
      exact ⟨_, (ek.symm k).2, hk⟩
  · rintro k e ⟨x₀, y₀⟩ ⟨x₁, y₁⟩ h0 h1
    obtain ⟨π, ⟨L, hL⟩, hπ0, hπ1, hmem, hder⟩ := hpath _ (ek.symm k).2 (toPt e)
      (concatenate x₀ y₀) (concatenate x₁ y₁) h0 h1
    have hd1 : fstL n n (concatenate x₁ y₁ - concatenate x₀ y₀) = x₁ - x₀ := by
      rw [map_sub]
      show fstCoord n n _ - fstCoord n n _ = _
      rw [fstCoord_concat, fstCoord_concat]
    have hd2 : lastL n n (concatenate x₁ y₁ - concatenate x₀ y₀) = y₁ - y₀ := by
      rw [map_sub]
      show last n n _ - last n n _ = _
      rw [last_concat, last_concat]
    have hN : ‖concatenate x₁ y₁ - concatenate x₀ y₀‖ ≤ ‖x₁ - x₀‖ + ‖y₁ - y₀‖ := by
      have := norm_le_split (concatenate x₁ y₁ - concatenate x₀ y₀)
      rwa [hd1, hd2] at this
    have hlip : ∀ T : Point (n + n) →L[ℝ] Point n, (∀ v, ‖T v‖ ≤ ‖v‖) →
        LipschitzOnWith L (fun τ => T (π τ)) (Icc 0 1) := fun T hT => by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
      rw [dist_eq_norm, ← map_sub]
      exact (hT _).trans (by rw [← dist_eq_norm]; exact hL.dist_le_mul a ha b hb)
    refine ⟨fun τ => fstL n n (π τ), fun τ => lastL n n (π τ), L, hlip _ norm_fstL_le,
      hlip _ norm_lastL_le, ?_, ?_, ?_, ?_, fun τ hτ => ?_, ?_⟩
    · show fstCoord n n (π 0) = _; rw [hπ0, fstCoord_concat]
    · show fstCoord n n (π 1) = _; rw [hπ1, fstCoord_concat]
    · show last n n (π 0) = _; rw [hπ0, last_concat]
    · show last n n (π 1) = _; rw [hπ1, last_concat]
    · have := hmem τ hτ
      show concatenate (toPt e) (concatenate (fstCoord n n (π τ)) (last n n (π τ))) ∈ _
      rwa [split_coords]
    · filter_upwards [hder] with τ hτ hmemτ
      obtain ⟨v, hv, hb⟩ := hτ hmemτ
      have hb' := hb.trans (mul_le_mul_of_nonneg_left hN hδ.le)
      refine ⟨fstL n n v, lastL n n v, (fstL n n).hasFDerivAt.comp_hasDerivAt τ hv,
        (lastL n n).hasFDerivAt.comp_hasDerivAt τ hv, ?_, ?_⟩
      · show ‖fstL n n v - (x₁ - x₀)‖ ≤ δ * (‖x₁ - x₀‖ + ‖y₁ - y₀‖)
        have e1 : fstL n n v - (x₁ - x₀) =
            fstL n n (v - (concatenate x₁ y₁ - concatenate x₀ y₀)) := by rw [map_sub, hd1]
        rw [e1]; exact (norm_fstL_le _).trans hb'
      · show ‖lastL n n v - (y₁ - y₀)‖ ≤ δ * (‖x₁ - x₀‖ + ‖y₁ - y₀‖)
        have e1 : lastL n n v - (y₁ - y₀) =
            lastL n n (v - (concatenate x₁ y₁ - concatenate x₀ y₀)) := by rw [map_sub, hd2]
        rw [e1]; exact (norm_lastL_le _).trans hb'

end LinearFlow
