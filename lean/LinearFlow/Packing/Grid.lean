module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Dividing a bounded range of coordinates into cubes
-/

@[expose] public section


noncomputable section
namespace LinearFlow

/-- Cubes of side `ς ≤ 1` that meet `[-M,M]^ι`: at most `((2M+2)/ς)^|ι|` of them. -/
theorem exists_grid (ι : Type*) [Fintype ι] [DecidableEq ι] {M ς : ℝ} (hM : 0 ≤ M) (hς : 0 < ς)
    (hς1 : ς ≤ 1) :
    ∃ G : Finset (ι → ℤ), (G.card : ℝ) ≤ ((2 * M + 2) / ς) ^ Fintype.card ι ∧
      ∀ v : ι → ℝ, (∀ i, |v i| ≤ M) → (fun i => ⌊v i / ς⌋) ∈ G := by
  refine ⟨Fintype.piFinset fun _ => Finset.Icc ⌊-M / ς⌋ ⌊M / ς⌋, ?_, fun v hv => ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
    push_cast
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    have hle : ⌊-M / ς⌋ ≤ ⌊M / ς⌋ := Int.floor_le_floor (by gcongr; linarith)
    have h1 : ((Finset.Icc ⌊-M / ς⌋ ⌊M / ς⌋).card : ℝ) = ⌊M / ς⌋ + 1 - ⌊-M / ς⌋ := by
      rw [Int.card_Icc]
      have h2 : ((⌊M / ς⌋ + 1 - ⌊-M / ς⌋).toNat : ℤ) = ⌊M / ς⌋ + 1 - ⌊-M / ς⌋ :=
        Int.toNat_of_nonneg (by omega)
      exact_mod_cast h2
    rw [h1]
    have h3 := Int.floor_le (M / ς)
    have h4 := Int.lt_floor_add_one (-M / ς)
    have h5 : (2 * M + 2) / ς = M / ς - (-M / ς) + 2 / ς := by field_simp; ring
    have h6 : 2 ≤ 2 / ς := by rw [le_div_iff₀ hς]; linarith
    rw [h5]; linarith
  · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨?_, ?_⟩
    · exact Int.floor_le_floor (by gcongr; exact (abs_le.1 (hv i)).1)
    · exact Int.floor_le_floor (by gcongr; exact (abs_le.1 (hv i)).2)

/-- Points in the same cube differ by at most the side length. -/
theorem abs_sub_le_of_floor_eq {a b ς : ℝ} (hς : 0 < ς) (h : ⌊a / ς⌋ = ⌊b / ς⌋) : |a - b| ≤ ς := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  have h2 : a / ς - b / ς = (a - b) / ς := by ring
  rw [h2, abs_div, abs_of_pos hς, div_lt_one hς] at h1
  exact h1.le

end LinearFlow
