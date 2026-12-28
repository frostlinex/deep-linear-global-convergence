module

public import LinearFlow.Pairs.Setup
public import LinearFlow.Def.Paths
public import LinearFlow.Def.Boxes

/-!
# Section 5.2: the finite definable partition of `𝒢`
-/

@[expose] public section


open Set Filter Topology WithLp MeasureTheory
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal
open scoped RealInnerProductSpace NNReal

noncomputable section
namespace LinearFlow

variable {n : ℕ} {S : OMinimal} {F : Point n → ℝ} {D : FrameData n} {B : Set (Point n)}

/-- Linear maps are definable. -/
theorem dfn_clm {n k : ℕ} (T : Point n →L[ℝ] Point k) : Dfn S fun y : Point n => T y := by
  refine Dfn.point fun i => ?_
  have h1 : ∀ y : Point n, T y i = ∑ j, y j * T (EuclideanSpace.single j (1:ℝ)) i := by
    intro y
    have h2 : y = ∑ j, y j • EuclideanSpace.single j (1:ℝ) := by
      have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y
      simpa using this.symm
    conv_lhs => rw [h2, map_sum]
    simp
  refine (congrArg (Dfn S) (funext h1)).mpr ?_
  exact Dfn.fsum fun j => (Dfn.coordinate Dfn.id j).mul (Dfn.const _)

/-- The parameter space of the family: `(q, μ)`. -/
abbrev Env (n : ℕ) := ℝ × (Fin n → ℝ)

theorem dfn_extD (i : ℕ) : Dfn S fun v : Fin n → ℝ => extD v i := by
  unfold extD
  by_cases h : i < n
  · simp only [h, dite_true]; fun_prop
  · simp only [h, dite_false]; fun_prop

theorem dfn_divs (j : ℕ) : Dfn S fun v : Fin n → ℝ => divs (extD v) j :=
  Dfn.prod _ fun i _ => dfn_extD i

/-- The scales are definable on the ball. -/
theorem dfn_scale (hn : 0 < n) (hB : IsOpen B) (hF : AnalyticOnNhd ℝ F B) (hFd : S.DefScalar B F)
    (c : ℕ → Fin n) (i : ℕ) :
    Dfn S ((B ×ˢ (univ : Set ℝ)).indicator (scaleOf F c i)) := by
  classical
  obtain ⟨-, -, heig, -⟩ := exists_frame_on_ball hn hB hF hFd
  by_cases hi : i = 0
  · have h1 := Dfn.ite (S := S) (defP_prod_univ (S.domain hFd)) (Dfn.const (1:ℝ)) (Dfn.const (0:ℝ))
    refine (congrArg (Dfn S) (funext fun p => ?_)).mpr h1
    by_cases hp : p ∈ B ×ˢ (univ : Set ℝ) <;> simp [hp, scaleOf, hi, indicator]
  · refine (congrArg (Dfn S) (funext fun p => ?_)).mpr (heig (c i)).abs
    by_cases hp : p ∈ B ×ˢ (univ : Set ℝ)
    · rw [indicator_of_mem hp, indicator_of_mem hp]; simp [scaleOf, hi]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]; simp

section
variable (hn : 0 < n) (hB : IsOpen B) (hF : AnalyticOnNhd ℝ F B) (hFd : S.DefScalar B F)
include hn hB hF hFd

/-- A definable total function that equals `y(q,μ,x)` for `x` in the ball. -/
theorem exists_dfn_yval : ∃ Y : Env n × Point n → Point n, Dfn S Y ∧
    ∀ e x, x ∈ B → Y (e, x) = yval F D e x := by
  refine ⟨fun z => toLp 2 fun a => ⟪D.U a, (B ×ˢ (univ : Set ℝ)).indicator (jet F (D.blk a)) (z.2, z.1.1)⟫ /
    divs (extD z.1.2) (D.blk a), ?_, fun e x hx => ?_⟩
  · refine Dfn.point fun a => ?_
    have h1 : Dfn S fun z : Env n × Point n =>
        (B ×ˢ (univ : Set ℝ)).indicator (jet F (D.blk a)) (z.2, z.1.1) :=
      (dfn_jet hn hB hF hFd (D.blk a)).comp (f := fun z : Env n × Point n => (z.2, z.1.1)) (by fun_prop)
    have h2 : Dfn S fun z : Env n × Point n => divs (extD z.1.2) (D.blk a) :=
      (dfn_divs (D.blk a)).comp (f := fun z : Env n × Point n => z.1.2) (by fun_prop)
    exact ((Dfn.const _).inner h1).div h2
  · ext a
    show ⟪D.U a, (B ×ˢ (univ : Set ℝ)).indicator (jet F (D.blk a)) (x, e.1)⟫ / _ = _
    rw [indicator_of_mem (show (x, e.1) ∈ B ×ˢ (univ : Set ℝ) from ⟨hx, mem_univ _⟩)]
    rfl

/-- The derivatives `y[ξ]`, `w[ξ]` are definable in `(q,μ,x,ξ)` for `x` in the ball. -/
theorem exists_dfn_der (l : ℕ) : ∃ Y : (Env n × Point n) × Point n → Point n, Dfn S Y ∧
    ∀ e x ξ, x ∈ B → Y ((e, x), ξ) =
      toLp 2 fun a => ⟪D.U a, spaceDeriv F (D.blk a + l) (x, e.1) ξ⟫ / divs (extD e.2) (D.blk a) := by
  refine ⟨fun z => toLp 2 fun a => ⟪D.U a, (B ×ˢ (univ : Set ℝ)).indicator
    (fun p => spaceDeriv F (D.blk a + l) p z.2) (z.1.2, z.1.1.1)⟫ /
    divs (extD z.1.1.2) (D.blk a), ?_, fun e x ξ hx => ?_⟩
  · refine Dfn.point fun a => ?_
    have h1 : Dfn S fun z : (Env n × Point n) × Point n => (B ×ˢ (univ : Set ℝ)).indicator
        (fun p => spaceDeriv F (D.blk a + l) p z.2) (z.1.2, z.1.1.1) :=
      (dfn_spaceDeriv hn hB hF hFd (D.blk a + l)).comp
        (f := fun z : (Env n × Point n) × Point n => ((z.1.2, z.1.1.1), z.2)) (by fun_prop)
    have h2 : Dfn S fun z : (Env n × Point n) × Point n => divs (extD z.1.1.2) (D.blk a) :=
      (dfn_divs (D.blk a)).comp (f := fun z : (Env n × Point n) × Point n => z.1.1.2) (by fun_prop)
    exact ((Dfn.const _).inner h1).div h2
  · ext a
    show ⟪D.U a, (B ×ˢ (univ : Set ℝ)).indicator (fun p => spaceDeriv F (D.blk a + l) p ξ) (x, e.1)⟫ / _ = _
    rw [indicator_of_mem (show (x, e.1) ∈ B ×ˢ (univ : Set ℝ) from ⟨hx, mem_univ _⟩)]

/-- The set `𝒢` is definable. -/
theorem defP_InG : DefP S fun z : Env n × Point n => InG F D B z.1 z.2 := by
  obtain ⟨Y, hY, hYe⟩ := exists_dfn_der (D := D) hn hB hF hFd 0
  obtain ⟨V, hV, hVe⟩ := exists_dfn_der (D := D) hn hB hF hFd 1
  let sc : ℕ → Env n × Point n → ℝ := fun i z =>
    (B ×ˢ (univ : Set ℝ)).indicator (scaleOf F D.c i) (z.2, z.1.1)
  have hsc : ∀ i, Dfn S (sc i) := fun i =>
    (dfn_scale hn hB hF hFd D.c i).comp (f := fun z : Env n × Point n => (z.2, z.1.1)) (by fun_prop)
  have hsce : ∀ i e x, x ∈ B → sc i (e, x) = D.sc F x e.1 i := fun i e x hx =>
    indicator_of_mem (show (x, e.1) ∈ B ×ˢ (univ : Set ℝ) from ⟨hx, mem_univ _⟩) _
  have hmem : DefP S fun z : Env n × Point n => z.2 ∈ B :=
    (show DefP S fun x => x ∈ B from S.domain hFd).comp Dfn.snd
  have hdiv : ∀ i, Dfn S fun z : Env n × Point n => extD z.1.2 i := fun i =>
    (dfn_extD i).comp (f := fun z : Env n × Point n => z.1.2) (by fun_prop)
  -- the definable reformulation
  have h1 : DefP S fun z : Env n × Point n => z.2 ∈ B ∧
      (∀ i : Fin D.m, sc i z ≤ extD z.1.2 i ∧ extD z.1.2 i ≤ 2 * sc i z) ∧
      (∀ i : Fin D.m, D.Bd ≤ sc (i + 1) z) ∧
      ∀ ξ : Point n, ‖ξ - zeroPartL D.blk D.U (Y (z, ξ))‖ ≤ D.η * ‖Y (z, ξ)‖ ∧
        ∀ i : Fin (D.m + 1), ‖coordProj {a | D.blk a = i} (V (z, ξ) - sc i z • diagMulL D.A (Y (z, ξ)))‖ ≤
          D.η * sc i z * ‖Y (z, ξ)‖ := by
    refine hmem.and (DefP.and ?_ (DefP.and ?_ (DefP.forall (DefP.and ?_ ?_))))
    · refine DefP.forall_fin fun i => DefP.and (DefP.le (hsc i) (hdiv i)) (DefP.le (hdiv i) ?_)
      exact (Dfn.const _).mul (hsc i)
    · exact DefP.forall_fin fun i => DefP.le (Dfn.const _) (hsc _)
    · have h2 : Dfn S fun p : (Env n × Point n) × Point n => zeroPartL D.blk D.U (Y p) :=
        (dfn_clm _).comp hY
      exact DefP.le (Dfn.norm (Dfn.snd.vsub h2)) ((Dfn.const _).mul hY.norm)
    · refine DefP.forall_fin fun i => ?_
      have h2 : Dfn S fun p : (Env n × Point n) × Point n => sc i p.1 := (hsc i).comp Dfn.fst
      have h3 : Dfn S fun p : (Env n × Point n) × Point n => diagMulL D.A (Y p) := (dfn_clm _).comp hY
      have h4 : Dfn S fun p : (Env n × Point n) × Point n => V p - sc i p.1 • diagMulL D.A (Y p) :=
        hV.vsub (h2.smul h3)
      exact DefP.le (Dfn.norm ((dfn_clm _).comp h4)) (((Dfn.const _).mul h2).mul hY.norm)
  refine h1.congr fun z => ?_
  obtain ⟨e, x⟩ := z
  refine and_congr_right fun hx => ?_
  have hx' : x ∈ B := hx
  have hY' : ∀ ξ, Y ((e, x), ξ) = yder F D e x ξ := fun ξ => hYe e x ξ hx'
  have hV' : ∀ ξ, V ((e, x), ξ) = wder F D e x ξ := fun ξ => hVe e x ξ hx'
  simp only [hsce _ e x hx', hY', hV']
  refine and_congr ?_ (and_congr ?_ (forall_congr' fun ξ => ?_))
  · exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩
  · constructor
    · intro h i h1 h2
      have := h ⟨i - 1, by omega⟩
      rwa [show ((⟨i - 1, by omega⟩ : Fin D.m) : ℕ) + 1 = i by simp; omega] at this
    · exact fun h i => h (i + 1) (by omega) (by omega)
  · constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun i hi => by rw [blockPart_eq]; exact h2 ⟨i, by omega⟩⟩
    · intro h
      exact ⟨h.space, fun i => by have := h.block i (by omega); rwa [blockPart_eq] at this⟩

/-- **Lemmas 3.1 and 5.1 combined.** Under Lemma 3.1, `𝒢` is a finite union of definable pieces,
and any two states of one piece with the same `(q,μ)` satisfy (5.1) and (5.2). -/
theorem exists_pair_pieces (hS : ControlledPaths S) (hU : Orthonormal ℝ D.U) {δ g ε : ℝ}
    (hη0 : 0 ≤ D.η) (hη : D.η ≤ 1 / 10) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 10) (hg : 0 < g)
    (hA : ∀ a, |D.A a| ≤ 1 / g) (hsmall : D.η * (1 + 3 * δ) + 3 * δ / g ≤ ε / 2) :
    ∃ (K : ℕ) (Q : Fin K → Env n × Point n → Prop), (∀ k, DefP S (Q k)) ∧
      (∀ z, InG F D B z.1 z.2 ↔ ∃ k, Q k z) ∧
      ∀ k e x₀ x₁, Q k (e, x₀) → Q k (e, x₁) →
        PairEst D ε (x₁ - x₀) (yval F D e x₁ - yval F D e x₀) (wval F D e x₁ - wval F D e x₀) := by
  obtain ⟨Y, hY, hYe⟩ := exists_dfn_yval (D := D) hn hB hF hFd
  have hP : DefP S fun z : Env n × (Point n × Point n) => InG F D B z.1 z.2.1 ∧ z.2.2 = Y (z.1, z.2.1) := by
    refine DefP.and ?_ (DefP.eq (by fun_prop) ?_)
    · exact (defP_InG (D := D) hn hB hF hFd).comp
        (f := fun z : Env n × (Point n × Point n) => (z.1, z.2.1)) (by fun_prop)
    · exact hY.comp (f := fun z : Env n × (Point n × Point n) => (z.1, z.2.1)) (by fun_prop)
  obtain ⟨K, Q, hQ, hQP, hpath⟩ := hS.pair hP hδ0
  refine ⟨K, fun k z => Q k (z.1, (z.2, Y z)), fun k => ?_, fun z => ?_, ?_⟩
  · exact (hQ k).comp (f := fun z : Env n × Point n => (z.1, (z.2, Y z))) (by fun_prop)
  · have := hQP (z.1, (z.2, Y z))
    rw [← this]
    simp
  · intro k e x₀ x₁ h0 h1
    obtain ⟨px, py, L, hpx, hpy, hx0, hx1, -, -, hmem, hder⟩ := hpath k e _ _ h0 h1
    have hG : ∀ τ ∈ Icc (0:ℝ) 1, InG F D B e (px τ) ∧ py τ = yval F D e (px τ) := fun τ hτ => by
      have h2 := (hQP _).2 ⟨k, hmem τ hτ⟩
      exact ⟨h2.1, h2.2.trans (hYe e _ h2.1.1)⟩
    have hx0B : x₀ ∈ B := ((hQP _).2 ⟨k, h0⟩).1.1
    have hx1B : x₁ ∈ B := ((hQP _).2 ⟨k, h1⟩).1.1
    refine pair_estimate hF le_rfl hU hη0 hη hδ0.le hδ hg hA hsmall hpx hpy hx0 hx1 hG ?_
    simpa only [hYe e _ hx0B, hYe e _ hx1B] using hder

end

end LinearFlow
