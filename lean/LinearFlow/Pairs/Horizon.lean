module

public import LinearFlow.Pairs.Cone
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Lemma 5.4: the estimate at the horizon
-/

@[expose] public section


open Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {n : ℕ}

/-- The coordinates that span `ker A_0`. -/
def kerSet (blk : Fin n → ℕ) (A : Fin n → ℝ) : Set (Fin n) := {a | blk a = 0 ∧ A a = 0}

/-- `ker A_0` as a subspace of `ℝⁿ`. -/
def kerSub (blk : Fin n → ℕ) (A : Fin n → ℝ) : Submodule ℝ (Point n) where
  carrier := {v | ∀ a ∉ kerSet blk A, v a = 0}
  add_mem' := fun {v w} hv hw a ha => by simp [hv a ha, hw a ha]
  zero_mem' := fun a _ => rfl
  smul_mem' := fun c v hv a ha => by simp [hv a ha]

/-- The kernel of `Ξ U_0 : ker A_0 → ℝ^ℓ`. -/
def stripSub {ℓ : ℕ} (blk : Fin n → ℕ) (A : Fin n → ℝ) (U : Fin n → Point n)
    (Ξ : Point n →L[ℝ] Point ℓ) : Submodule ℝ (Point n) :=
  kerSub blk A ⊓ LinearMap.ker ((Ξ.comp (zeroPartL blk U) : Point n →L[ℝ] Point ℓ) : Point n →ₗ[ℝ] Point ℓ)

theorem coordProj_mem_kerSub (blk : Fin n → ℕ) (A : Fin n → ℝ) (y : Point n) :
    coordProj (kerSet blk A) y ∈ kerSub blk A := by
  classical
  intro a ha
  rw [coordProj_apply, ite_eq_right ha]

theorem coordProj_split {I I' : Set (Fin n)} (h : Disjoint I I') (y : Point n) :
    coordProj (I ∪ I') y = coordProj I y + coordProj I' y := by
  classical
  ext a
  rw [PiLp.add_apply, coordProj_apply, coordProj_apply, coordProj_apply]
  by_cases h1 : a ∈ I
  · have : a ∉ I' := fun h2 => Set.disjoint_left.1 h h1 h2
    simp [h1, this]
  · simp [h1]

theorem norm_coordProj_mono {I I' : Set (Fin n)} (h : I ⊆ I') (y : Point n) :
    ‖coordProj I y‖ ≤ ‖coordProj I' y‖ := by
  classical
  have : coordProj I y = coordProj I (coordProj I' y) := by
    ext a
    rw [coordProj_apply, coordProj_apply, coordProj_apply]
    by_cases h1 : a ∈ I
    · simp [h1, h h1]
    · simp [h1]
  rw [this]
  exact norm_coordProj_le _ _

/-- `U_0 y_0` depends only on block `0`. -/
theorem zeroPart_block (blk : Fin n → ℕ) (U : Fin n → Point n) (y : Point n) :
    zeroPart blk U (coordProj {a | blk a = 0} y) = zeroPart blk U y := by
  classical
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : blk a = 0
  · simp [h, coordProj_apply]
  · simp [h]

/-- The arithmetic at the end of the proof of Lemma 5.4: the coefficients of `p` add up to at
most `1/2`. -/
theorem horizon_arith {p P Ph q X Cn c₁ c₂ b g ε κ ν δh η : ℝ} (hg : 0 < g)
    (hκ : κ ≤ 1 / 4) (hν0 : 0 < ν) (hp0 : 0 ≤ p)
    (hεκ : Cn * ε ≤ g * κ / 3) (h1 : 16 * Cn * δh ≤ ν) (h2 : 8 * κ * X ≤ ν)
    (h3 : 16 * Cn * η * X ≤ ν) (hX0 : 0 ≤ X)
    (hpb : p ≤ P + (c₁ * b + ε / 2 * (Cn * p)) / g + c₁ * b)
    (hq : ν * q ≤ c₂ * b + δh * (2 * (Cn * p)) +
      X * (2 * η * (Cn * p) + (c₁ * b + ε / 2 * (Cn * p)) / g + κ * p))
    (htri : P ≤ Ph + q) :
    p ≤ 2 * Ph + 2 * (c₁ * (1 + 1 / g) + (c₂ + X * (c₁ / g)) / ν) * b := by
  have k1 : ε / 2 * (Cn * p) / g ≤ κ / 6 * p := by
    rw [div_le_iff₀ hg]
    have := mul_le_mul_of_nonneg_right hεκ hp0
    linarith
  have hsplit : (c₁ * b + ε / 2 * (Cn * p)) / g = c₁ * (1 / g) * b + ε / 2 * (Cn * p) / g := by ring
  rw [hsplit] at hpb hq
  have e2 : δh * (2 * (Cn * p)) ≤ ν / 8 * p := by
    have := mul_le_mul_of_nonneg_right h1 hp0
    linarith
  have e3 : X * (2 * η * (Cn * p)) ≤ ν / 8 * p := by
    have := mul_le_mul_of_nonneg_right h3 hp0
    linarith
  have e4 : X * (κ * p) ≤ ν / 8 * p := by
    have := mul_le_mul_of_nonneg_right h2 hp0
    linarith
  have e5 : X * (ε / 2 * (Cn * p) / g) ≤ ν / 48 * p := by
    have := mul_le_mul_of_nonneg_left k1 hX0
    linarith
  have e6 : q ≤ (c₂ + X * (c₁ / g)) / ν * b + 19 / 48 * p := by
    have e7 : ν * ((c₂ + X * (c₁ / g)) / ν * b + 19 / 48 * p) =
        (c₂ + X * (c₁ / g)) * b + ν * (19 / 48) * p := by field_simp
    refine le_of_mul_le_mul_left ?_ hν0
    rw [e7]
    have e8 : X * (2 * η * (Cn * p) + (c₁ * (1 / g) * b + ε / 2 * (Cn * p) / g) + κ * p) =
        X * (2 * η * (Cn * p)) + X * (c₁ / g) * b + X * (ε / 2 * (Cn * p) / g) + X * (κ * p) := by
      ring
    rw [e8] at hq
    linarith
  have k2 : κ / 6 * p ≤ 1 / 24 * p := by
    have := mul_le_mul_of_nonneg_right hκ hp0
    linarith
  linarith

/-- **Lemma 5.4.** `p ≤ 2 |P^h Δy_0| + C₂ b` at the horizon, where `b = e^{-βT}` and `P^h` is the
orthogonal projection on the kernel of `Ξ U_0 : ker A_0 → ℝ^ℓ`. The hypothesis `hν` says that the
least singular value of this map is at least `ν`. The case `ℓ = 0` is included. -/
theorem horizon_estimate {ℓ : ℕ} {D : FrameData n} (hU : Orthonormal ℝ D.U)
    (hblk : ∀ a, D.blk a ≤ D.m) (hmn : D.m ≤ n) {g ε κ ν δh : ℝ} (hg : 0 < g) (hκ0 : 0 < κ)
    (hκ : κ ≤ 1 / 4) (hε : 0 < ε) (hν0 : 0 < ν) (hη0 : 0 ≤ D.η) (hδh : 0 ≤ δh)
    (hgap : ∀ a, D.A a ≠ 0 → g ≤ |D.A a|) (hεκ : √(2 * (n + 1)) * ε ≤ g * κ / 3)
    (Ξ : Point n →L[ℝ] Point ℓ) (h1 : 16 * √(2 * (n + 1)) * δh ≤ ν) (h2 : 8 * κ * ‖Ξ‖ ≤ ν)
    (h3 : 16 * √(2 * (n + 1)) * D.η * ‖Ξ‖ ≤ ν)
    (hν : ∀ v ∈ kerSub D.blk D.A, v ∈ (stripSub D.blk D.A D.U Ξ)ᗮ →
      ν * ‖v‖ ≤ ‖Ξ (zeroPart D.blk D.U v)‖)
    {Δx Δy Δw : Point n} (hpair : PairEst D ε Δx Δy Δw)
    (hcone : InCone D.blk D.A D.m κ Δy) {b c₁ c₂ : ℝ} (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁)
    (hy : ∀ i, 1 ≤ i → i ≤ D.m → ‖blockPart D.blk i Δy‖ ≤ c₁ * b)
    (hw : ‖blockPart D.blk 0 Δw‖ ≤ c₁ * b) (hΞ : ‖Ξ Δx‖ ≤ c₂ * b + δh * ‖Δx‖) :
    pMax D.blk D.A D.m Δy ≤ 2 * ‖(stripSub D.blk D.A D.U Ξ).starProjection Δy‖ +
      2 * (c₁ * (1 + 1 / g) + (c₂ + ‖Ξ‖ * (c₁ / g)) / ν) * b := by
  classical
  set Cn := √(2 * ((n : ℝ) + 1)) with hCn
  have hCn0 : 0 < Cn := by positivity
  set p := pMax D.blk D.A D.m Δy with hp
  have hp0 : 0 ≤ p := pMax_nonneg _
  have hN : ‖Δy‖ ≤ Cn * p := norm_le_pMax hblk hmn hκ fun i hi => (hcone i hi).trans (by nlinarith)
  let P0 := coordProj (kerSet D.blk D.A)
  let Ip : Set (Fin n) := {a | D.blk a = 0 ∧ 0 < D.A a}
  -- the positive directions of block 0
  have hPpos : ‖coordProj Ip Δy‖ ≤ (c₁ * b + ε / 2 * (Cn * p)) / g := by
    obtain ⟨ab, hab0, -, hblock⟩ := hpair.block
    have e1 := hblock 0 (Nat.zero_le _)
    rw [hab0, one_smul, mul_one] at e1
    have e2 : g * ‖coordProj Ip Δy‖ ≤ ‖coordProj Ip (diagMul D.A Δy)‖ := by
      have hsq : (g * ‖coordProj Ip Δy‖) ^ 2 ≤ ‖coordProj Ip (diagMul D.A Δy)‖ ^ 2 := by
        rw [mul_pow, norm_sq_part, norm_sq_part, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [coordProj_apply, coordProj_apply]
        split_ifs with ha
        · have h4 := hgap a ha.2.ne'
          show g ^ 2 * Δy a ^ 2 ≤ (D.A a * Δy a) ^ 2
          rw [mul_pow, ← sq_abs (D.A a)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le h4 2) (sq_nonneg _)
        · simp
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have hsub : Ip ⊆ {a | D.blk a = 0} := fun a ha => ha.1
    have e3 : ‖coordProj Ip (diagMul D.A Δy)‖ ≤ ‖coordProj Ip Δw‖ + ‖coordProj Ip (Δw - diagMul D.A Δy)‖ := by
      have : coordProj Ip (diagMul D.A Δy) = coordProj Ip Δw - coordProj Ip (Δw - diagMul D.A Δy) := by
        rw [map_sub]; abel
      rw [this]; exact norm_sub_le _ _
    have e4 : ‖coordProj Ip Δw‖ ≤ c₁ * b := by
      rw [blockPart_eq] at hw
      exact (norm_coordProj_mono hsub _).trans hw
    have e5 : ‖coordProj Ip (Δw - diagMul D.A Δy)‖ ≤ ε / 2 * (Cn * p) := by
      rw [blockPart_eq] at e1
      exact (norm_coordProj_mono hsub _).trans (e1.trans (by gcongr))
    rw [le_div_iff₀ hg]
    linarith
  -- (5.10)
  have hpb : p ≤ ‖P0 Δy‖ + (c₁ * b + ε / 2 * (Cn * p)) / g + c₁ * b := by
    obtain ⟨i, hi, hact⟩ := exists_pMax D.blk D.A D.m Δy
    have hpi : p = posN D.blk D.A i Δy := hact
    have hnn : 0 ≤ (c₁ * b + ε / 2 * (Cn * p)) / g := by positivity
    have hc₁b : 0 ≤ c₁ * b := by positivity
    by_cases h0 : i = 0
    · have e1 : posSet D.blk D.A i = kerSet D.blk D.A ∪ Ip := by
        ext a
        simp only [posSet, kerSet, Ip, h0, mem_ofPred_eq, mem_union]
        constructor
        · rintro ⟨ha, hA⟩
          rcases hA.eq_or_lt with h | h
          · exact Or.inl ⟨ha, h.symm⟩
          · exact Or.inr ⟨ha, h⟩
        · rintro (⟨ha, hA⟩ | ⟨ha, hA⟩)
          · exact ⟨ha, hA.ge⟩
          · exact ⟨ha, hA.le⟩
      have e2 : Disjoint (kerSet D.blk D.A) Ip :=
        Set.disjoint_left.2 fun a ha ha' => ha'.2.ne' ha.2
      have e3 : posN D.blk D.A i Δy = ‖P0 Δy + coordProj Ip Δy‖ := by
        rw [posN, e1, coordProj_split e2]
      have := norm_add_le (P0 Δy) (coordProj Ip Δy)
      linarith
    · have e1 := hy i (Nat.one_le_iff_ne_zero.2 h0) hi
      rw [blockPart_eq] at e1
      have e2 : posN D.blk D.A i Δy ≤ c₁ * b := (norm_coordProj_mono (I := posSet D.blk D.A i)
        (I' := {a | D.blk a = i}) (fun a ha => ha.1) _).trans e1
      have := norm_nonneg (P0 Δy)
      linarith
  -- (5.11)
  have hxb : ‖Δx - zeroPart D.blk D.U (P0 Δy)‖ ≤
      2 * D.η * (Cn * p) + (c₁ * b + ε / 2 * (Cn * p)) / g + κ * p := by
    have e1 : ({a | D.blk a = 0} : Set (Fin n)) = kerSet D.blk D.A ∪ (Ip ∪ negSet D.blk D.A 0) := by
      ext a
      simp only [kerSet, Ip, negSet, mem_ofPred_eq, mem_union]
      constructor
      · intro ha
        rcases lt_trichotomy (D.A a) 0 with h | h | h
        · exact Or.inr (Or.inr ⟨ha, h⟩)
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr (Or.inl ⟨ha, h⟩)
      · rintro (h | h | h) <;> exact h.1
    have d1 : Disjoint Ip (negSet D.blk D.A 0) := Set.disjoint_left.2 fun a ha ha' => absurd ha.2 ha'.2.le.not_gt
    have d2 : Disjoint (kerSet D.blk D.A) (Ip ∪ negSet D.blk D.A 0) := by
      refine Set.disjoint_left.2 fun a ha ha' => ?_
      rcases ha' with h | h
      · exact h.2.ne' ha.2
      · exact h.2.ne ha.2
    have e2 : zeroPart D.blk D.U Δy = zeroPart D.blk D.U (P0 Δy) +
        zeroPart D.blk D.U (coordProj Ip Δy + coordProj (negSet D.blk D.A 0) Δy) := by
      rw [← zeroPart_block, e1, coordProj_split d2, coordProj_split d1, ← zeroPartL_apply, map_add]
      rfl
    have e3 : Δx - zeroPart D.blk D.U (P0 Δy) = (Δx - zeroPart D.blk D.U Δy) +
        zeroPart D.blk D.U (coordProj Ip Δy + coordProj (negSet D.blk D.A 0) Δy) := by
      rw [e2]; abel
    rw [e3]
    refine (norm_add_le _ _).trans ?_
    have e4 := (norm_zeroPart_le (blk := D.blk) hU
      (coordProj Ip Δy + coordProj (negSet D.blk D.A 0) Δy)).trans (norm_add_le _ _)
    have e5 : ‖coordProj (negSet D.blk D.A 0) Δy‖ ≤ κ * p := hcone 0 (Nat.zero_le _)
    have e6 : ‖Δx - zeroPart D.blk D.U Δy‖ ≤ 2 * D.η * (Cn * p) :=
      hpair.space.trans (mul_le_mul_of_nonneg_left hN (by positivity))
    linarith
  -- (5.12): the component of `P0 Δy` orthogonal to the kernel of `Ξ U_0`
  set 𝒦 := stripSub D.blk D.A D.U Ξ with h𝒦
  have hPh : 𝒦.starProjection Δy = 𝒦.starProjection (P0 Δy) := by
    have e1 : Δy - P0 Δy ∈ 𝒦ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : a ∈ kerSet D.blk D.A
      · have : (Δy - P0 Δy) a = 0 := by
          show Δy a - coordProj (kerSet D.blk D.A) Δy a = 0
          rw [coordProj_apply, ite_eq_left ha, sub_self]
        rw [this]; simp
      · have : v a = 0 := hv.1 a ha
        rw [this]; simp
    have e2 := (Submodule.starProjection_apply_eq_zero_iff 𝒦).2 e1
    rw [map_sub, sub_eq_zero] at e2
    exact e2
  have hq : ν * ‖P0 Δy - 𝒦.starProjection (P0 Δy)‖ ≤ ‖Ξ (zeroPart D.blk D.U (P0 Δy))‖ := by
    have e1 : 𝒦.starProjection (P0 Δy) ∈ 𝒦 := Submodule.starProjection_apply_mem _ _
    have e2 : P0 Δy - 𝒦.starProjection (P0 Δy) ∈ kerSub D.blk D.A :=
      Submodule.sub_mem _ (coordProj_mem_kerSub _ _ _) e1.1
    have e3 : P0 Δy - 𝒦.starProjection (P0 Δy) ∈ 𝒦ᗮ := Submodule.sub_starProjection_mem_orthogonal _
    refine (hν _ e2 e3).trans (le_of_eq ?_)
    have e4 : Ξ (zeroPart D.blk D.U (𝒦.starProjection (P0 Δy))) = 0 := e1.2
    congr 1
    rw [← zeroPartL_apply, ← zeroPartL_apply, map_sub, map_sub]
    rw [zeroPartL_apply, zeroPartL_apply, e4, sub_zero]
  have hΞ1 : ‖Ξ (zeroPart D.blk D.U (P0 Δy))‖ ≤ c₂ * b + δh * (2 * (Cn * p)) +
      ‖Ξ‖ * (2 * D.η * (Cn * p) + (c₁ * b + ε / 2 * (Cn * p)) / g + κ * p) := by
    have e1 : Ξ (zeroPart D.blk D.U (P0 Δy)) = Ξ Δx - Ξ (Δx - zeroPart D.blk D.U (P0 Δy)) := by
      rw [map_sub]; abel
    rw [e1]
    refine (norm_sub_le _ _).trans (add_le_add (hΞ.trans ?_) ?_)
    · have : ‖Δx‖ ≤ 2 * (Cn * p) := hpair.size.trans (by linarith)
      have := mul_le_mul_of_nonneg_left this hδh
      linarith
    · exact (Ξ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxb (norm_nonneg _))
  -- combination
  have htri : ‖P0 Δy‖ ≤ ‖𝒦.starProjection Δy‖ + ‖P0 Δy - 𝒦.starProjection (P0 Δy)‖ := by
    rw [hPh]
    have := norm_add_le (𝒦.starProjection (P0 Δy)) (P0 Δy - 𝒦.starProjection (P0 Δy))
    rwa [add_sub_cancel] at this
  set q := ‖P0 Δy - 𝒦.starProjection (P0 Δy)‖ with hqdef
  set X := ‖Ξ‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  exact horizon_arith hg hκ hν0 hp0 hεκ h1 (by linarith [h2]) (by linarith [h3])
    (norm_nonneg _) hpb (hq.trans hΞ1) htri

end LinearFlow
