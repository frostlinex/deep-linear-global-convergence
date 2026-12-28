module

public import LinearFlow.Packing.ClassData

/-!
# Items (4)-(6) and (9): the numerical parameters, chosen in the order of Section 5.1

`ν` and `X = ‖Ξ‖` are fixed first, then `κ`, then `g`, `ε`, then `B`, `δ`, `η`.
-/

@[expose] public section


noncomputable section
namespace LinearFlow

theorem Cn_pos (n : ℕ) : 0 < Cn n := by unfold Cn; positivity

def δhOf (n : ℕ) (ν : ℝ) : ℝ := ν / (16 * Cn n)
def κOf (ν X : ℝ) : ℝ := min (1 / 4) (ν / (8 * (X + 1)))
def εOf (n : ℕ) (γ g κ : ℝ) : ℝ := min (γ / 2) (g * κ / 3) / Cn n
def BdOf (n : ℕ) (ε : ℝ) : ℝ := max 1 (6 * n / ε)
def δOf (g ε : ℝ) : ℝ := min (1 / 10) (g * ε / 12)
def ηOf (n : ℕ) (ε ν X : ℝ) : ℝ := min (1 / 10) (min (ε / 8) (ν / (16 * Cn n * (X + 1))))
def ωOf (n : ℕ) (ρ ϑ : ℝ) : ℝ := min 1 (ρ * ϑ / (4 * n * Real.log 5 + 1))

section
variable {n : ℕ} {ν X γ g κ ε ρ ϑ : ℝ}

theorem δhOf_pos (hν : 0 < ν) : 0 < δhOf n ν := by have := Cn_pos n; unfold δhOf; positivity

theorem δhOf_spec : 16 * Cn n * δhOf n ν = ν := by
  have := (Cn_pos n).ne'; unfold δhOf; field_simp

theorem δhOf_le (hν : 0 < ν) : δhOf n ν ≤ ν / 16 := by
  have h1 : 1 ≤ Cn n := by
    unfold Cn; rw [Real.one_le_sqrt]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
  unfold δhOf
  apply div_le_div_of_nonneg_left hν.le (by norm_num); linarith

theorem κOf_pos (hν : 0 < ν) (hX : 0 ≤ X) : 0 < κOf ν X := by unfold κOf; positivity

theorem κOf_le : κOf ν X ≤ 1 / 4 := min_le_left _ _

theorem κOf_spec (hν : 0 < ν) (hX : 0 ≤ X) : 8 * κOf ν X * X ≤ ν := by
  have h1 : κOf ν X ≤ ν / (8 * (X + 1)) := min_le_right _ _
  calc 8 * κOf ν X * X ≤ 8 * (ν / (8 * (X + 1))) * X := by gcongr
    _ = ν * (X / (X + 1)) := by field_simp
    _ ≤ ν * 1 := by
        gcongr; exact (div_le_one (by positivity)).2 (by linarith)
    _ = ν := mul_one ν

theorem εOf_pos (hγ : 0 < γ) (hg : 0 < g) (hκ : 0 < κ) : 0 < εOf n γ g κ := by
  have := Cn_pos n; unfold εOf; positivity

theorem Cn_mul_εOf : Cn n * εOf n γ g κ = min (γ / 2) (g * κ / 3) := by
  have := (Cn_pos n).ne'; unfold εOf; field_simp

theorem εOf_lt (hγ : 0 < γ) : Cn n * εOf n γ g κ < γ := by
  rw [Cn_mul_εOf]; exact (min_le_left _ _).trans_lt (by linarith)

theorem εOf_le : Cn n * εOf n γ g κ ≤ g * κ / 3 := by rw [Cn_mul_εOf]; exact min_le_right _ _

theorem BdOf_one : 1 ≤ BdOf n ε := le_max_left _ _

theorem BdOf_spec (hε : 0 < ε) : 3 * (n:ℝ) ≤ ε / 2 * BdOf n ε := by
  have h1 : 6 * (n:ℝ) / ε ≤ BdOf n ε := le_max_right _ _
  calc 3 * (n:ℝ) = ε / 2 * (6 * n / ε) := by field_simp; ring
    _ ≤ _ := by gcongr

theorem δOf_pos (hg : 0 < g) (hε : 0 < ε) : 0 < δOf g ε := by unfold δOf; positivity

theorem δOf_le : δOf g ε ≤ 1 / 10 := min_le_left _ _

theorem ηOf_pos (hε : 0 < ε) (hν : 0 < ν) (hX : 0 ≤ X) : 0 < ηOf n ε ν X := by
  have := Cn_pos n; unfold ηOf; positivity

theorem ηOf_le : ηOf n ε ν X ≤ 1 / 10 := min_le_left _ _

theorem ηOf_spec (hν : 0 < ν) (hX : 0 ≤ X) : 16 * Cn n * ηOf n ε ν X * X ≤ ν := by
  have h0 := Cn_pos n
  have h1 : ηOf n ε ν X ≤ ν / (16 * Cn n * (X + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  calc 16 * Cn n * ηOf n ε ν X * X ≤ 16 * Cn n * (ν / (16 * Cn n * (X + 1))) * X := by gcongr
    _ = ν * (X / (X + 1)) := by field_simp
    _ ≤ ν * 1 := by
        gcongr; exact (div_le_one (by positivity)).2 (by linarith)
    _ = ν := mul_one ν

/-- The inequality of item (6) used in Lemma 5.1. -/
theorem small_spec (hg : 0 < g) (hε : 0 < ε) (hν : 0 < ν) (hX : 0 ≤ X) :
    ηOf n ε ν X * (1 + 3 * δOf g ε) + 3 * δOf g ε / g ≤ ε / 2 := by
  have h1 : ηOf n ε ν X ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 := δOf_le (g := g) (ε := ε)
  have h3 : δOf g ε ≤ g * ε / 12 := min_le_right _ _
  have h4 := ηOf_pos (n := n) hε hν hX
  have h5 := δOf_pos hg hε
  have h6 : 3 * δOf g ε / g ≤ ε / 4 := by rw [div_le_iff₀ hg]; linarith
  have h7 : ηOf n ε ν X * (1 + 3 * δOf g ε) ≤ ε / 8 * (1 + 3 * (1 / 10)) := by gcongr
  linarith

theorem log5_nonneg : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)

theorem ωOf_pos (hρ : 0 < ρ) (hϑ : 0 < ϑ) : 0 < ωOf n ρ ϑ := by
  have := log5_nonneg; unfold ωOf; positivity

theorem ωOf_le : ωOf n ρ ϑ ≤ 1 := min_le_left _ _

theorem ωOf_spec (hρ : 0 < ρ) (hϑ : 0 < ϑ) : 4 * n * ωOf n ρ ϑ * Real.log 5 ≤ ρ * ϑ := by
  have h0 := log5_nonneg
  have h1 : ωOf n ρ ϑ ≤ ρ * ϑ / (4 * n * Real.log 5 + 1) := min_le_right _ _
  have h2 : (0:ℝ) ≤ 4 * n * Real.log 5 := by positivity
  calc 4 * n * ωOf n ρ ϑ * Real.log 5 ≤ 4 * n * (ρ * ϑ / (4 * n * Real.log 5 + 1)) * Real.log 5 := by gcongr
    _ = ρ * ϑ * ((4 * n * Real.log 5) / (4 * n * Real.log 5 + 1)) := by ring
    _ ≤ ρ * ϑ * 1 := by
        gcongr; exact (div_le_one (by positivity)).2 (by linarith)
    _ = ρ * ϑ := mul_one _

end
end LinearFlow
