module

public import LinearFlow.Semialg.Transfer
public import DefinableGradient.SliceCoordinates
public import DefinableGradient.Definitions
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# The semialgebraic sets form an o-minimal structure

A subset of `ℝⁿ` is semialgebraic if finitely many polynomials exist whose signs at a point decide
whether the point belongs to the set. The theorem of Tarski and Seidenberg says that projections
of semialgebraic sets are semialgebraic. With this a value of the type `OMinimal` is constructed, so
that the hypothesis `S : OMinimal` of the main theorems can be discharged.
-/

@[expose] public section


open Set WithLp MvPolynomial
open DefinableGradient

noncomputable section
namespace LinearFlow

/-- `A` is semialgebraic: membership is decided by the signs of finitely many polynomials. -/
def SemiAlg {n : ℕ} (A : Set (Point n)) : Prop :=
  ∃ s : Finset (MvPolynomial (Fin n) ℝ), ∀ x y : Point n,
    (∀ p ∈ s, SS (eval x.ofLp p) (eval y.ofLp p)) → x ∈ A → y ∈ A

theorem SemiAlg.compl {n : ℕ} {A : Set (Point n)} (h : SemiAlg A) : SemiAlg Aᶜ := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, fun x y hxy hx hy => hx (hs y x (fun p hp => (hxy p hp).symm) hy)⟩

theorem SemiAlg.inter {n : ℕ} {A B : Set (Point n)} (hA : SemiAlg A) (hB : SemiAlg B) : SemiAlg (A ∩ B) := by
  classical
  obtain ⟨s, hs⟩ := hA
  obtain ⟨t, ht⟩ := hB
  exact ⟨s ∪ t, fun x y hxy hx => ⟨hs x y (fun p hp => hxy p (Finset.mem_union_left _ hp)) hx.1,
    ht x y (fun p hp => hxy p (Finset.mem_union_right _ hp)) hx.2⟩⟩

theorem SemiAlg.union {n : ℕ} {A B : Set (Point n)} (hA : SemiAlg A) (hB : SemiAlg B) : SemiAlg (A ∪ B) := by
  have := (hA.compl.inter hB.compl).compl
  rwa [compl_inter, compl_compl, compl_compl] at this

/-- A convex subset of the line is described by the signs of `t - a` and `t - b`. -/
theorem convex_signs {I : Set ℝ} (hI : Convex ℝ I) :
    ∃ s : Finset ℝ, ∀ t u : ℝ, (∀ c ∈ s, SS (t - c) (u - c)) → t ∈ I → u ∈ I := by
  classical
  have hord := hI.ordConnected
  -- a point of `I` below `u`
  have hlow : ∃ s : Finset ℝ, ∀ t u : ℝ, (∀ c ∈ s, SS (t - c) (u - c)) → t ∈ I → u ≤ t → u ∈ I ∨ ∃ v ∈ I, v < u := by
    by_cases hb : BddBelow I
    · refine ⟨{sInf I}, fun t u h ht hut => ?_⟩
      have h1 := h (sInf I) (Finset.mem_singleton_self _)
      have h2 : sInf I ≤ t := csInf_le hb ht
      rcases h2.eq_or_lt with h3 | h3
      · have h4 : u - sInf I = 0 := h1.eq_zero_iff.1 (by linarith)
        left; rw [show u = t by linarith]; exact ht
      · right
        obtain ⟨v, hv, hv'⟩ := exists_lt_of_csInf_lt ⟨t, ht⟩ (show sInf I < u by linarith [h1.1.1 (by linarith)])
        exact ⟨v, hv, hv'⟩
    · exact ⟨∅, fun t u _ _ _ => Or.inr (not_bddBelow_iff.1 hb u)⟩
  have hupp : ∃ s : Finset ℝ, ∀ t u : ℝ, (∀ c ∈ s, SS (t - c) (u - c)) → t ∈ I → t ≤ u → u ∈ I ∨ ∃ v ∈ I, u < v := by
    by_cases hb : BddAbove I
    · refine ⟨{sSup I}, fun t u h ht hut => ?_⟩
      have h1 := h (sSup I) (Finset.mem_singleton_self _)
      have h2 : t ≤ sSup I := le_csSup hb ht
      rcases h2.eq_or_lt with h3 | h3
      · have h4 : u - sSup I = 0 := h1.eq_zero_iff.1 (by linarith)
        left; rw [show u = t by linarith]; exact ht
      · right
        obtain ⟨v, hv, hv'⟩ := exists_lt_of_lt_csSup ⟨t, ht⟩ (show u < sSup I by linarith [h1.2.1 (by linarith)])
        exact ⟨v, hv, hv'⟩
    · exact ⟨∅, fun t u _ _ _ => Or.inr (not_bddAbove_iff.1 hb u)⟩
  obtain ⟨s₁, h₁⟩ := hlow
  obtain ⟨s₂, h₂⟩ := hupp
  refine ⟨s₁ ∪ s₂, fun t u h ht => ?_⟩
  rcases le_total u t with h3 | h3
  · rcases h₁ t u (fun c hc => h c (Finset.mem_union_left _ hc)) ht h3 with h4 | ⟨v, hv, hv'⟩
    · exact h4
    · exact hord.out hv ht ⟨hv'.le, h3⟩
  · rcases h₂ t u (fun c hc => h c (Finset.mem_union_right _ hc)) ht h3 with h4 | ⟨v, hv, hv'⟩
    · exact h4
    · exact hord.out ht hv ⟨h3, hv'.le⟩

theorem semiAlg_polynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) {I : Set ℝ} (hI : Convex ℝ I) :
    SemiAlg {x : Point n | eval x.ofLp p ∈ I} := by
  classical
  obtain ⟨s, hs⟩ := convex_signs hI
  refine ⟨s.image fun c => p - C c, fun x y hxy hx => hs _ _ (fun c hc => ?_) hx⟩
  have := hxy _ (Finset.mem_image_of_mem _ hc)
  simpa using this

/-- Pull back under a renaming of the variables. -/
theorem SemiAlg.rename {n m : ℕ} {A : Set (Point n)} (hA : SemiAlg A) (σ : Fin n → Fin m) :
    SemiAlg {z : Point m | (toLp 2 (z.ofLp ∘ σ) : Point n) ∈ A} := by
  classical
  obtain ⟨s, hs⟩ := hA
  refine ⟨s.image (MvPolynomial.rename σ), fun x y hxy hx => hs _ _ (fun p hp => ?_) hx⟩
  have := hxy _ (Finset.mem_image_of_mem _ hp)
  simpa only [eval_rename] using this

/-! ### Projections -/

/-- A polynomial in `n + 1` variables as a polynomial in the last variable. -/
def lastVar (n : ℕ) : MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] Polynomial (MvPolynomial (Fin n) ℝ) :=
  aeval fun i => Fin.lastCases (motive := fun _ => Polynomial (MvPolynomial (Fin n) ℝ)) Polynomial.X
    (fun i => Polynomial.C (X i)) i

theorem lastVar_C {n : ℕ} (a : ℝ) : lastVar n (C a) = Polynomial.C (C a) := by
  rw [lastVar, aeval_C, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

theorem lastVar_X_last {n : ℕ} : lastVar n (X (Fin.last n)) = Polynomial.X := by
  rw [lastVar, aeval_X, Fin.lastCases_last]

theorem lastVar_X_castSucc {n : ℕ} (i : Fin n) : lastVar n (X i.castSucc) = Polynomial.C (X i) := by
  rw [lastVar, aeval_X, Fin.lastCases_castSucc]

theorem eval_lastVar {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) (z : Point (n + 1)) :
    ((lastVar n p).map (eval (dropLast z).ofLp)).eval (z (Fin.last n)) = eval z.ofLp p := by
  let f : MvPolynomial (Fin (n + 1)) ℝ →+* ℝ := (Polynomial.evalRingHom (z (Fin.last n))).comp
    ((Polynomial.mapRingHom (eval (dropLast z).ofLp)).comp (lastVar n).toRingHom)
  have hf : ∀ p, f p = ((lastVar n p).map (eval (dropLast z).ofLp)).eval (z (Fin.last n)) := fun _ => rfl
  have h : f = eval z.ofLp := by
    refine ringHom_ext (fun a => ?_) fun i => ?_
    · rw [hf, lastVar_C, Polynomial.map_C, Polynomial.eval_C, eval_C, eval_C]
    · rw [hf, eval_X]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [lastVar_X_last, Polynomial.map_X, Polynomial.eval_X]
      · rw [lastVar_X_castSucc, Polynomial.map_C, Polynomial.eval_C, eval_X]; rfl
  rw [← hf, h]

/-- **Tarski-Seidenberg.** -/
theorem SemiAlg.dropLast {n : ℕ} {A : Set (Point (n + 1))} (hA : SemiAlg A) :
    SemiAlg (DefinableGradient.dropLast '' A) := by
  classical
  obtain ⟨s, hs⟩ := hA
  obtain ⟨s', hs'⟩ := sign_transfer (s.image (lastVar n))
  refine ⟨s', ?_⟩
  rintro _ y hxy ⟨z, hz, rfl⟩
  obtain ⟨φ, hφ⟩ := hs' (eval (DefinableGradient.dropLast z).ofLp) (eval y.ofLp) hxy
  -- the point over `y` that corresponds to `z`
  let w : Point (n + 1) := toLp 2 (Fin.snoc y.ofLp (φ (z (Fin.last n))))
  have hw : DefinableGradient.dropLast w = y := by
    ext i
    show Fin.snoc (α := fun _ => ℝ) y.ofLp (φ (z (Fin.last n))) i.castSucc = y i
    rw [Fin.snoc_castSucc]
  have hwl : w (Fin.last n) = φ (z (Fin.last n)) := Fin.snoc_last (α := fun _ => ℝ) _ _
  refine ⟨w, hs z w (fun p hp => ?_) hz, hw⟩
  have h1 := hφ _ (Finset.mem_image_of_mem _ hp) (z (Fin.last n))
  rw [eval_lastVar p z] at h1
  have h2 := eval_lastVar p w
  rw [hw, hwl] at h2
  rwa [h2] at h1

/-! ### Subsets of the line -/

/-- Semialgebraic subsets of the line are finite unions of convex sets. -/
theorem SemiAlg.finiteConvexUnion {A : Set (Point 1)} (hA : SemiAlg A) :
    FiniteConvexUnion (singletonCoord ⁻¹' A) := by
  classical
  obtain ⟨s, hs⟩ := hA
  -- the polynomials in one variable and their roots
  let q : MvPolynomial (Fin 1) ℝ → Polynomial ℝ := fun p => aeval (fun _ => Polynomial.X) p
  have hq : ∀ p t, (q p).eval t = eval (singletonCoord t).ofLp p := by
    intro p t
    induction p using MvPolynomial.induction_on with
    | C a => simp [q]
    | add p₁ p₂ h1 h2 => simp only [q, map_add, Polynomial.eval_add] at h1 h2 ⊢; rw [h1, h2]
    | mul_X p i h =>
      simp only [q, map_mul, Polynomial.eval_mul, aeval_X, Polynomial.eval_X, eval_X] at h ⊢
      rw [h]; rfl
  let Z : Finset ℝ := s.biUnion fun p => (q p).roots.toFinset
  -- the position relative to the roots
  let τ : ℝ → Z → SignType := fun t z => SignType.sign (t - (z : ℝ))
  have hconv : ∀ σ : Z → SignType, Convex ℝ {t | τ t = σ} := by
    intro σ
    have h1 : {t | τ t = σ} = ⋂ z : Z, {t | SignType.sign (t - (z : ℝ)) = σ z} := by
      ext t; simp only [mem_ofPred_eq, mem_iInter, τ, funext_iff]
    rw [h1]
    refine convex_iInter fun z => ?_
    cases h : σ z
    · simp only [SignType.zero_eq_zero, sign_eq_zero_iff, sub_eq_zero]
      exact convex_singleton (z : ℝ)
    · simp only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff, sub_neg]
      exact convex_Iio (z : ℝ)
    · simp only [SignType.pos_eq_one, sign_eq_one_iff, sub_pos]
      exact convex_Ioi (z : ℝ)
  have hsame : ∀ t u, τ t = τ u → singletonCoord t ∈ A → singletonCoord u ∈ A := by
    intro t u htu
    refine hs _ _ fun p hp => ?_
    rw [← hq, ← hq]
    by_cases h0 : q p = 0
    · rw [h0, Polynomial.eval_zero, Polynomial.eval_zero]; exact SS.refl 0
    by_cases hne : t = u
    · rw [hne]; exact SS.refl _
    refine ss_of_no_root' fun r hr h1 => hne ?_
    have hrZ : r ∈ Z := Finset.mem_biUnion.2 ⟨p, hp, by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots h0]; exact h1⟩
    have h2 : SignType.sign (t - r) = SignType.sign (u - r) := congrFun htu ⟨r, hrZ⟩
    have h3 : SS (t - r) (u - r) := ss_iff.2 h2
    rcases mem_uIcc.1 hr with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · have h6 : ¬ 0 < t - r := by linarith
      have h7 : ¬ 0 < u - r := fun h => h6 (h3.1.2 h)
      have h8 : u = r := by linarith
      have := h3.eq_zero_iff.2 (by linarith); linarith
    · have h6 : ¬ 0 < u - r := by linarith
      have h7 : ¬ 0 < t - r := fun h => h6 (h3.1.1 h)
      have h8 : t = r := by linarith
      have := h3.eq_zero_iff.1 (by linarith); linarith
  refine ⟨(fun σ => {t | τ t = σ}) '' (τ '' (singletonCoord ⁻¹' A)), (toFinite _).image _, ?_, ?_⟩
  · rintro _ ⟨σ, -, rfl⟩; exact hconv σ
  · ext t
    rw [mem_sUnion]
    constructor
    · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, ht⟩
      exact hsame u t (show τ u = τ t from (show τ t = τ u from ht).symm) hu
    · intro ht
      exact ⟨_, ⟨τ t, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩

/-- **The o-minimal structure of semialgebraic sets.** -/
def semialgebraic : OMinimal where
  sets _ _ := {A | SemiAlg A}
  polynomial := by
    intro n _ p I hI
    exact semiAlg_polynomial p hI
  boolean := by
    intro n _ A B hA hB
    exact ⟨SemiAlg.inter hA hB, SemiAlg.union hA hB, SemiAlg.inter hA (SemiAlg.compl hB)⟩
  product := by
    intro n m _ _ A B hA hB
    have h1 := (SemiAlg.rename hA (Fin.castAdd m)).inter (SemiAlg.rename hB (Fin.natAdd n))
    refine (congrArg SemiAlg ?_).mpr h1
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      constructor
      · show (toLp 2 ((concatenate x y).ofLp ∘ Fin.castAdd m) : Point n) ∈ A
        have : (toLp 2 ((concatenate x y).ofLp ∘ Fin.castAdd m) : Point n) = x := by
          ext i; exact Fin.append_left _ _ i
        rwa [this]
      · show (toLp 2 ((concatenate x y).ofLp ∘ Fin.natAdd n) : Point m) ∈ B
        have : (toLp 2 ((concatenate x y).ofLp ∘ Fin.natAdd n) : Point m) = y := by
          ext i; exact Fin.append_right _ _ i
        rwa [this]
    · rintro ⟨hx, hy⟩
      refine ⟨_, hx, _, hy, ?_⟩
      ext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact Fin.append_left _ _ i
      · exact Fin.append_right _ _ i
  projection := by
    intro n _ A hA
    exact SemiAlg.dropLast hA
  line := by
    intro A hA
    exact SemiAlg.finiteConvexUnion hA


end LinearFlow
