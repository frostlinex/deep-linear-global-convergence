module

public import LinearFlow.Semialg.Extend
public import Mathlib.Algebra.Polynomial.CancelLeads
public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.Analysis.Polynomial.Order

/-!
# Transfer of sign patterns

For finitely many polynomials `P ∈ R[X]` there are finitely many elements of `R` such that for any two
ring homomorphisms `f, g : R → ℝ` that give these elements the same signs there is an increasing
bijection `φ` of `ℝ` with `sign P^f(t) = sign P^g(φ(t))` for all `t` and all `P`. This is the content of
the theorem of Tarski and Seidenberg. The proof is an induction on the degree in the spirit of
Cohen and Hörmander.
-/

@[expose] public section


open Polynomial Set Filter Topology

noncomputable section
namespace LinearFlow

variable {R : Type*} [CommRing R]

/-! ### Pseudo-remainders -/

theorem exists_pseudo_rem (Q : R[X]) (hQ : 0 < Q.natDegree) (P : R[X]) :
    ∃ (k : ℕ) (A B : R[X]), C Q.leadingCoeff ^ k * P = A * Q + B ∧ B.natDegree < Q.natDegree := by
  induction h : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ m ih =>
    subst h
    by_cases hlt : P.natDegree < Q.natDegree
    · exact ⟨0, 0, P, by simp, hlt⟩
    push Not at hlt
    have hP : 0 < P.natDegree := hQ.trans_le hlt
    obtain ⟨k, A, B, h1, h2⟩ := ih _ (natDegree_cancelLeads_lt_of_natDegree_le_natDegree hlt hP) (Q.cancelLeads P) rfl
    refine ⟨k + 1, A + C Q.leadingCoeff ^ k * (C P.leadingCoeff * X ^ (P.natDegree - Q.natDegree)), B, ?_, h2⟩
    have h3 : Q.cancelLeads P = C Q.leadingCoeff * P - C P.leadingCoeff * X ^ (P.natDegree - Q.natDegree) * Q := by
      rw [cancelLeads, Nat.sub_eq_zero_of_le hlt, pow_zero, mul_one]
    rw [h3] at h1
    calc C Q.leadingCoeff ^ (k + 1) * P
        = C Q.leadingCoeff ^ k * (C Q.leadingCoeff * P - C P.leadingCoeff * X ^ (P.natDegree - Q.natDegree) * Q) +
            C Q.leadingCoeff ^ k * (C P.leadingCoeff * X ^ (P.natDegree - Q.natDegree)) * Q := by ring
      _ = _ := by rw [h1]; ring

/-- A pseudo-remainder of `P` modulo `Q`. -/
def prem (P Q : R[X]) : R[X] :=
  if h : 0 < Q.natDegree then (exists_pseudo_rem Q h P).choose_spec.choose_spec.choose else 0

theorem natDegree_prem {P Q : R[X]} (h : 0 < Q.natDegree) : (prem P Q).natDegree < Q.natDegree := by
  rw [prem, dite_eq_left h]
  exact (exists_pseudo_rem Q h P).choose_spec.choose_spec.choose_spec.2

theorem prem_eval (P : R[X]) {Q : R[X]} (h : 0 < Q.natDegree) :
    ∃ k : ℕ, ∀ (f : R →+* ℝ) (z : ℝ), (Q.map f).eval z = 0 →
      f Q.leadingCoeff ^ k * (P.map f).eval z = ((prem P Q).map f).eval z := by
  refine ⟨(exists_pseudo_rem Q h P).choose, fun f z hz => ?_⟩
  have h1 := (exists_pseudo_rem Q h P).choose_spec.choose_spec.choose_spec.1
  have h2 : prem P Q = (exists_pseudo_rem Q h P).choose_spec.choose_spec.choose := by
    rw [prem, dite_eq_left h]
  rw [← h2] at h1
  have h3 := congrArg (fun p => (p.map f).eval z) h1
  simpa [hz] using h3

/-! ### Signs -/

theorem SS.of_mul_pow {a a' x x' : ℝ} (ha : SS a a') (h0 : a ≠ 0) {k : ℕ} (h : SS (a ^ k * x) (a' ^ k * x')) :
    SS x x' := by
  rw [ss_iff] at *
  rw [sign_mul, sign_mul, sign_pow, sign_pow, ← ha] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (sign_ne_zero.2 h0)) h

theorem SS.mul_left {x x' : ℝ} (a : ℝ) (h : SS x x') : SS (a * x) (a * x') := by
  rw [ss_iff] at *; rw [sign_mul, sign_mul, h]

theorem ss_atTop {p : ℝ[X]} (hp : 0 < p.natDegree) : ∀ᶠ t in atTop, SS (p.eval t) p.leadingCoeff := by
  have hdeg : 0 < p.degree := natDegree_pos_iff_degree_pos.1 hp
  have hne : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h => by rw [h, natDegree_zero] at hp; omega
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [(p.tendsto_atBot_of_leadingCoeff_nonpos hdeg h.le).eventually_lt_atBot 0] with t ht
    exact ⟨⟨fun h' => absurd ht (not_lt.2 h'.le), fun h' => absurd h (not_lt.2 h'.le)⟩, ⟨fun _ => h, fun _ => ht⟩⟩
  · filter_upwards [(p.tendsto_atTop_of_leadingCoeff_nonneg hdeg h.le).eventually_gt_atTop 0] with t ht
    exact ⟨⟨fun _ => h, fun _ => ht⟩, ⟨fun h' => absurd ht (not_lt.2 h'.le), fun h' => absurd h (not_lt.2 h'.le)⟩⟩

theorem ss_atBot {p : ℝ[X]} (hp : 0 < p.natDegree) :
    ∀ᶠ t in atBot, SS (p.eval t) ((-1) ^ p.natDegree * p.leadingCoeff) := by
  have h1 : (p.comp (-X)).natDegree = p.natDegree := by rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  have h2 := ss_atTop (p := p.comp (-X)) (by rwa [h1])
  rw [comp_neg_X_leadingCoeff_eq] at h2
  filter_upwards [tendsto_neg_atBot_atTop.eventually h2] with t ht
  simpa [eval_comp] using ht

/-! ### Truncations -/

/-- The polynomials obtained by erasing leading terms. -/
def truncs (Q : R[X]) : Finset R[X] := by
  classical exact (Finset.range (Q.support.card + 1)).image fun j => eraseLead^[j] Q

theorem mem_truncs {Q Q' : R[X]} : Q' ∈ truncs Q ↔ ∃ j ≤ Q.support.card, eraseLead^[j] Q = Q' := by
  classical
  simp only [truncs, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

theorem natDegree_iterate_eraseLead (Q : R[X]) (j : ℕ) : (eraseLead^[j] Q).natDegree ≤ Q.natDegree := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact (eraseLead_natDegree_le_aux).trans ih

theorem map_eraseLead {Q : R[X]} {f : R →+* ℝ} (h : f Q.leadingCoeff = 0) : (eraseLead Q).map f = Q.map f := by
  have h1 := congrArg (Polynomial.map f) (eraseLead_add_C_mul_X_pow Q)
  rwa [Polynomial.map_add, Polynomial.map_mul, map_C, h, C_0, zero_mul, add_zero] at h1

/-- A polynomial with a nonzero image has the same image as a truncation whose leading coefficient
does not vanish. -/
theorem exists_trunc {f g : R →+* ℝ} (Q : R[X]) (h : ∀ Q' ∈ truncs Q, SS (f Q'.leadingCoeff) (g Q'.leadingCoeff)) :
    Q.map f = 0 ∨ ∃ Q' ∈ truncs Q, Q.map f = Q'.map f ∧ Q.map g = Q'.map g ∧ f Q'.leadingCoeff ≠ 0 := by
  induction hm : Q.support.card generalizing Q with
  | zero =>
    left
    have : Q = 0 := by rwa [Finset.card_eq_zero, support_eq_empty] at hm
    rw [this, Polynomial.map_zero]
  | succ m ih =>
    have hQ0 : Q ≠ 0 := fun h0 => by rw [h0] at hm; simp at hm
    by_cases h0 : f Q.leadingCoeff = 0
    swap
    · exact Or.inr ⟨Q, mem_truncs.2 ⟨0, Nat.zero_le _, rfl⟩, rfl, rfl, h0⟩
    have h1 := h Q (mem_truncs.2 ⟨0, Nat.zero_le _, rfl⟩)
    have h2 : g Q.leadingCoeff = 0 := h1.eq_zero_iff.1 h0
    have hcard : Q.eraseLead.support.card = m := by
      have := card_support_eraseLead' hm; exact this
    have hsub : truncs Q.eraseLead ⊆ truncs Q := by
      intro Q' hQ'
      obtain ⟨j, hj, hj'⟩ := mem_truncs.1 hQ'
      refine mem_truncs.2 ⟨j + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply]; exact hj'
    rcases ih Q.eraseLead (fun Q' hQ' => h Q' (hsub hQ')) hcard with h3 | ⟨Q', hQ', h3, h4, h5⟩
    · left; rw [← map_eraseLead h0]; exact h3
    · exact Or.inr ⟨Q', hsub hQ', by rw [← map_eraseLead h0]; exact h3, by rw [← map_eraseLead h2]; exact h4, h5⟩

/-! ### The induction -/

theorem sign_transfer_aux (D : ℕ) : ∀ (k : ℕ) (s : Finset R[X]), (∀ P ∈ s, P.natDegree ≤ D) →
    (s.filter fun P => P.natDegree = D).card ≤ k →
    ∃ s' : Finset R, ∀ f g : R →+* ℝ, (∀ c ∈ s', SS (f c) (g c)) →
      ∃ φ : ℝ ≃o ℝ, ∀ P ∈ s, ∀ t, SS ((P.map f).eval t) ((P.map g).eval (φ t)) := by
  classical
  induction D with
  | zero =>
    intro k s hs _
    refine ⟨s.image fun P => P.coeff 0, fun f g h => ⟨OrderIso.refl ℝ, fun P hP t => ?_⟩⟩
    have h1 : P = C (P.coeff 0) := eq_C_of_natDegree_le_zero (hs P hP)
    rw [h1]
    simpa using h _ (Finset.mem_image_of_mem _ hP)
  | succ D ihD =>
    intro k
    induction k with
    | zero =>
      intro s hs hk
      refine ihD _ s (fun P hP => ?_) le_rfl
      have h1 : P ∉ s.filter fun P => P.natDegree = D + 1 := by
        rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hk)]; simp
      have h2 : P.natDegree ≠ D + 1 := fun h => h1 (Finset.mem_filter.2 ⟨hP, h⟩)
      have := hs P hP
      omega
    | succ k ih =>
      intro s hs hk
      by_cases hex : ∃ P ∈ s, P.natDegree = D + 1
      swap
      · push Not at hex
        exact ihD _ s (fun P hP => by have := hs P hP; have := hex P hP; omega) le_rfl
      obtain ⟨P, hPs, hPD⟩ := hex
      let 𝒬 : Finset R[X] := insert (derivative P) (s.erase P)
      let T : Finset R[X] := 𝒬.biUnion truncs
      let s₁ : Finset R[X] := 𝒬 ∪ insert P.eraseLead ((T.filter fun Q => 0 < Q.natDegree).image fun Q => prem P Q)
      have hder : (derivative P).natDegree ≤ D := by
        have := natDegree_derivative_lt (p := P) (by omega); omega
      have h𝒬 : ∀ Q ∈ 𝒬, Q.natDegree ≤ D + 1 := by
        intro Q hQ
        rcases Finset.mem_insert.1 hQ with rfl | hQ
        · omega
        · exact hs Q (Finset.mem_of_mem_erase hQ)
      have hT : ∀ Q ∈ T, Q.natDegree ≤ D + 1 := by
        intro Q hQ
        obtain ⟨Q₀, hQ₀, hQ'⟩ := Finset.mem_biUnion.1 hQ
        obtain ⟨j, -, rfl⟩ := mem_truncs.1 hQ'
        exact (natDegree_iterate_eraseLead Q₀ j).trans (h𝒬 Q₀ hQ₀)
      have hnew : ∀ Q ∈ insert P.eraseLead ((T.filter fun Q => 0 < Q.natDegree).image fun Q => prem P Q),
          Q.natDegree ≤ D := by
        intro Q hQ
        rcases Finset.mem_insert.1 hQ with rfl | hQ
        · have := eraseLead_natDegree_le P; omega
        · obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.1 hQ
          have h1 := (Finset.mem_filter.1 hQ')
          have h2 := natDegree_prem (P := P) h1.2
          have h3 := hT Q' h1.1
          omega
      obtain ⟨s₁', hs₁'⟩ := ih s₁ (fun Q hQ => by
          rcases Finset.mem_union.1 hQ with hQ | hQ
          · exact h𝒬 Q hQ
          · have := hnew Q hQ; omega) (by
          -- the number of polynomials of top degree has decreased
          have h1 : (s₁.filter fun P => P.natDegree = D + 1) ⊆ (s.filter fun P => P.natDegree = D + 1).erase P := by
            intro Q hQ
            obtain ⟨hQ1, hQ2⟩ := Finset.mem_filter.1 hQ
            rcases Finset.mem_union.1 hQ1 with h | h
            · rcases Finset.mem_insert.1 h with rfl | h
              · omega
              · exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase h,
                  Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase h, hQ2⟩⟩
            · have := hnew Q h; omega
          have h2 := Finset.card_le_card h1
          rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hPs, hPD⟩)] at h2
          omega)
      refine ⟨s₁' ∪ insert P.leadingCoeff (T.image fun Q => Q.leadingCoeff), fun f g hfg => ?_⟩
      obtain ⟨φ, hφ⟩ := hs₁' f g fun c hc => hfg c (Finset.mem_union_left _ hc)
      have hlcP : SS (f P.leadingCoeff) (g P.leadingCoeff) :=
        hfg _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      have hlcT : ∀ Q ∈ T, SS (f Q.leadingCoeff) (g Q.leadingCoeff) := fun Q hQ =>
        hfg _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hQ)))
      by_cases hf0 : f P.leadingCoeff = 0
      · -- the leading term is not visible
        have hg0 : g P.leadingCoeff = 0 := hlcP.eq_zero_iff.1 hf0
        refine ⟨φ, fun Q hQ t => ?_⟩
        by_cases hQP : Q = P
        · rw [hQP, ← map_eraseLead hf0, ← map_eraseLead hg0]
          exact hφ _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)) t
        · exact hφ Q (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hQP, hQ⟩))) t
      have hg0 : g P.leadingCoeff ≠ 0 := fun h => hf0 (hlcP.eq_zero_iff.2 h)
      have hnf : (P.map f).natDegree = D + 1 := by rw [natDegree_map_of_leadingCoeff_ne_zero f hf0, hPD]
      have hng : (P.map g).natDegree = D + 1 := by rw [natDegree_map_of_leadingCoeff_ne_zero g hg0, hPD]
      have hlf : (P.map f).leadingCoeff = f P.leadingCoeff := leadingCoeff_map_of_leadingCoeff_ne_zero f hf0
      have hlg : (P.map g).leadingCoeff = g P.leadingCoeff := leadingCoeff_map_of_leadingCoeff_ne_zero g hg0
      have hd0 : derivative (P.map f) ≠ 0 := fun h => by
        have h1 := derivative_eq_zero.1 h; omega
      obtain ⟨φ', h1, h2⟩ := extend_iso (ι := 𝒬) (q := fun Q => (Q : R[X]).map f) (q' := fun Q => (Q : R[X]).map g)
        (p := P.map f) (p' := P.map g) (φ := φ) (fun Q t => hφ Q (Finset.mem_union_left _ Q.2) t)
        (i₀ := ⟨derivative P, Finset.mem_insert_self _ _⟩) (derivative_map P f).symm (derivative_map P g).symm hd0
        (fun h => by rw [h, natDegree_zero] at hng; omega) (by
          -- the sign of `P` at the roots of the other polynomials
          rintro ⟨Q, hQ⟩ hQ0 z hz
          have hz' : (Q.map f).eval z = 0 := hz
          rcases exists_trunc (f := f) (g := g) Q (fun Q' hQ' => hlcT Q' (Finset.mem_biUnion.2 ⟨Q, hQ, hQ'⟩)) with
            h3 | ⟨Q', hQ', h3, h4, h5⟩
          · exact absurd h3 hQ0
          have hQ'T : Q' ∈ T := Finset.mem_biUnion.2 ⟨Q, hQ, hQ'⟩
          have hroot : (Q'.map f).eval z = 0 := by rw [← h3]; exact hz'
          have hrootg : (Q'.map g).eval (φ z) = 0 := by
            rw [← h4]; exact (hφ Q (Finset.mem_union_left _ hQ) z).eq_zero_iff.1 hz'
          have hpos : 0 < Q'.natDegree := by
            by_contra h6
            have h7 : Q' = C (Q'.coeff 0) := eq_C_of_natDegree_le_zero (by omega)
            rw [h7] at hroot h5
            simp only [map_C, eval_C, leadingCoeff_C] at hroot h5
            exact h5 hroot
          obtain ⟨k', hk'⟩ := prem_eval P hpos
          have h6 := hφ (prem P Q') (Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hQ'T, hpos⟩)))) z
          rw [← hk' f z hroot, ← hk' g (φ z) hrootg] at h6
          exact (hlcT Q' hQ'T).of_mul_pow h5 h6) (by
          have e1 := ss_atTop (p := P.map f) (by omega)
          have e2 := φ.tendsto_atTop.eventually (ss_atTop (p := P.map g) (by omega))
          filter_upwards [e1, e2] with t h3 h4
          rw [hlf] at h3; rw [hlg] at h4
          exact h3.trans (hlcP.trans h4.symm)) (by
          have e1 := ss_atBot (p := P.map f) (by omega)
          have e2 := φ.tendsto_atBot.eventually (ss_atBot (p := P.map g) (by omega))
          filter_upwards [e1, e2] with t h3 h4
          rw [hlf, hnf] at h3; rw [hlg, hng] at h4
          exact h3.trans ((hlcP.mul_left _).trans h4.symm))
      refine ⟨φ', fun Q hQ t => ?_⟩
      by_cases hQP : Q = P
      · rw [hQP]; exact h2 t
      · exact h1 ⟨Q, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hQP, hQ⟩)⟩ t

/-- **Transfer of sign patterns.** -/
theorem sign_transfer (s : Finset R[X]) :
    ∃ s' : Finset R, ∀ f g : R →+* ℝ, (∀ c ∈ s', SS (f c) (g c)) →
      ∃ φ : ℝ ≃o ℝ, ∀ P ∈ s, ∀ t, SS ((P.map f).eval t) ((P.map g).eval (φ t)) := by
  classical
  exact sign_transfer_aux (s.sup natDegree) _ s (fun P hP => Finset.le_sup (f := natDegree) hP) le_rfl

end LinearFlow
