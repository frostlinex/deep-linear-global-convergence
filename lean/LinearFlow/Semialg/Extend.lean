module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Order.Hom.Set
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Sign patterns and increasing bijections of the line

Let `φ` be an increasing bijection of `ℝ` that carries the signs of finitely many polynomials `q i`
to the signs of the polynomials `q' i`. If the derivative of `p` is among the `q i` and `φ` respects the
signs of `p` and `p'` at the roots of the `q i` and near `±∞`, then `φ` can be changed so that it also
respects the signs of `p` and `p'` everywhere.
-/

@[expose] public section


open Polynomial Set Filter Topology

noncomputable section
namespace LinearFlow

/-- `x` and `y` have the same sign. -/
def SS (x y : ℝ) : Prop := (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0)

theorem ss_iff {x y : ℝ} : SS x y ↔ SignType.sign x = SignType.sign y := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy <;>
    simp [SS, hx, hy, hx.le, hy.le, not_lt.2, sign_neg, sign_pos, sign_zero]

theorem SS.refl (x : ℝ) : SS x x := ⟨Iff.rfl, Iff.rfl⟩
theorem SS.symm {x y : ℝ} (h : SS x y) : SS y x := ⟨h.1.symm, h.2.symm⟩
theorem SS.trans {x y z : ℝ} (h : SS x y) (h' : SS y z) : SS x z := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem SS.eq_zero_iff {x y : ℝ} (h : SS x y) : x = 0 ↔ y = 0 := by
  constructor
  · rintro rfl
    refine le_antisymm (not_lt.1 fun h1 => lt_irrefl _ (h.1.2 h1)) (not_lt.1 fun h1 => lt_irrefl _ (h.2.2 h1))
  · rintro rfl
    refine le_antisymm (not_lt.1 fun h1 => lt_irrefl _ (h.1.1 h1)) (not_lt.1 fun h1 => lt_irrefl _ (h.2.1 h1))

/-- An increasing bijection of the line that moves one point inside an interval and is the identity
outside. -/
theorem exists_bump {a b u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) :
    ∃ ψ : ℝ ≃o ℝ, ψ u = v ∧ (∀ t, t ∉ Ioo a b → ψ t = t) ∧ ∀ t ∈ Ioo a b, ψ t ∈ Ioo a b := by
  -- the piecewise linear map
  let f : ℝ → ℝ → ℝ → ℝ := fun u v t =>
    if t ≤ a then t else if t ≤ u then a + (t - a) * ((v - a) / (u - a))
      else if t ≤ b then b - (b - t) * ((b - v) / (b - u)) else t
  have hmem : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, ∀ t ∈ Ioo a b, f u v t ∈ Ioo a b := by
    intro u hu v hv t ht
    have h1 : 0 < (v - a) / (u - a) := div_pos (sub_pos.2 hv.1) (sub_pos.2 hu.1)
    have h2 : 0 < (b - v) / (b - u) := div_pos (sub_pos.2 hv.2) (sub_pos.2 hu.2)
    simp only [f, not_le.2 ht.1, ite_false]
    split_ifs with h3 h4
    · have h5 : (t - a) * ((v - a) / (u - a)) ≤ v - a := by
        rw [mul_div_assoc', div_le_iff₀ (sub_pos.2 hu.1), mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (sub_pos.2 hv.1).le
      constructor
      · nlinarith [mul_pos (sub_pos.2 ht.1) h1]
      · linarith [hv.2]
    · push Not at h3
      have h5 : (b - t) * ((b - v) / (b - u)) ≤ b - v := by
        rw [mul_div_assoc', div_le_iff₀ (sub_pos.2 hu.2), mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (sub_pos.2 hv.2).le
      constructor
      · linarith [hv.1]
      · nlinarith [mul_pos (sub_pos.2 ht.2) h2]
    · exact absurd ht.2.le h4
  have hout : ∀ u v t, t ∉ Ioo a b → u ∈ Ioo a b → f u v t = t := by
    intro u v t ht hu
    simp only [f]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd ⟨not_le.1 h1, h2.trans_lt hu.2⟩ ht
    · have h4 : t = b := le_antisymm h3 (not_lt.1 fun h => ht ⟨not_le.1 h1, h⟩)
      rw [h4]; ring
    · rfl
  have hinv : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, ∀ t, f u v (f v u t) = t := by
    intro u hu v hv t
    by_cases ht : t ∈ Ioo a b
    swap
    · rw [hout v u t ht hv, hout u v t ht hu]
    have hua := sub_pos.2 hu.1; have hub := sub_pos.2 hu.2
    have hva := sub_pos.2 hv.1; have hvb := sub_pos.2 hv.2
    have h1 := hmem v hv u hu t ht
    by_cases h2 : t ≤ v
    · have h3 : f v u t = a + (t - a) * ((u - a) / (v - a)) := by
        simp only [f, not_le.2 ht.1, h2, ite_false, ite_true]
      have h4 : f v u t ≤ u := by
        rw [h3]
        have : (t - a) * ((u - a) / (v - a)) ≤ u - a := by
          rw [mul_div_assoc', div_le_iff₀ hva, mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith) hua.le
        linarith
      have h5 : f u v (f v u t) = a + (f v u t - a) * ((v - a) / (u - a)) := by
        have h6 : ∀ s, a < s → s ≤ u → f u v s = a + (s - a) * ((v - a) / (u - a)) := by
          intro s hs1 hs2
          simp only [f, not_le.2 hs1, hs2, ite_false, ite_true]
        exact h6 _ h1.1 h4
      rw [h5, h3]; field_simp; ring
    · push Not at h2
      have h3 : f v u t = b - (b - t) * ((b - u) / (b - v)) := by
        simp only [f, not_le.2 ht.1, not_le.2 h2, ht.2.le, ite_false, ite_true]
      have h4 : u < f v u t := by
        rw [h3]
        have : (b - t) * ((b - u) / (b - v)) < b - u := by
          rw [mul_div_assoc', div_lt_iff₀ hvb, mul_comm]
          exact mul_lt_mul_of_pos_left (by linarith) hub
        linarith
      have h5 : f u v (f v u t) = b - (b - f v u t) * ((b - v) / (b - u)) := by
        have h6 : ∀ s, a < s → u < s → s ≤ b → f u v s = b - (b - s) * ((b - v) / (b - u)) := by
          intro s hs1 hs2 hs3
          simp only [f, not_le.2 hs1, not_le.2 hs2, hs3, ite_false, ite_true]
        exact h6 _ h1.1 h4 h1.2.le
      rw [h5, h3]; field_simp; ring
  have hmono : StrictMono (f u v) := by
    have hua := sub_pos.2 hu.1; have hub := sub_pos.2 hu.2
    have h1 : 0 < (v - a) / (u - a) := div_pos (sub_pos.2 hv.1) hua
    have h2 : 0 < (b - v) / (b - u) := div_pos (sub_pos.2 hv.2) hub
    have hin : ∀ t, a < t → t ≤ u → f u v t = a + (t - a) * ((v - a) / (u - a)) := fun t h3 h4 => by
      simp only [f, not_le.2 h3, h4, ite_false, ite_true]
    have hin' : ∀ t, u < t → t ≤ b → f u v t = b - (b - t) * ((b - v) / (b - u)) := fun t h3 h4 => by
      simp only [f, not_le.2 (hu.1.trans h3), not_le.2 h3, h4, ite_false, ite_true]
    have hle : ∀ t, a < t → t ≤ u → f u v t ≤ v := fun t h3 h4 => by
      rw [hin t h3 h4]
      have : (t - a) * ((v - a) / (u - a)) ≤ v - a := by
        rw [mul_div_assoc', div_le_iff₀ hua, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (sub_pos.2 hv.1).le
      linarith
    have hlt : ∀ t, u < t → t ≤ b → v < f u v t := fun t h3 h4 => by
      rw [hin' t h3 h4]
      have : (b - t) * ((b - v) / (b - u)) < b - v := by
        rw [mul_div_assoc', div_lt_iff₀ hub, mul_comm]
        exact mul_lt_mul_of_pos_left (by linarith) (sub_pos.2 hv.2)
      linarith
    intro s t hst
    by_cases hs : s ∈ Ioo a b <;> by_cases ht : t ∈ Ioo a b
    · rcases le_or_gt t u with h3 | h3
      · rw [hin s hs.1 (hst.le.trans h3), hin t ht.1 h3]
        nlinarith [mul_pos (sub_pos.2 hst) h1]
      · rcases le_or_gt s u with h4 | h4
        · exact (hle s hs.1 h4).trans_lt (hlt t h3 ht.2.le)
        · rw [hin' s h4 hs.2.le, hin' t h3 ht.2.le]
          nlinarith [mul_pos (sub_pos.2 hst) h2]
    · rw [hout u v t ht hu]
      have h3 : b ≤ t := not_lt.1 fun h => ht ⟨hs.1.trans hst, h⟩
      exact (hmem u hu v hv s hs).2.trans_le h3
    · rw [hout u v s hs hu]
      have h3 : s ≤ a := not_lt.1 fun h => hs ⟨h, hst.trans ht.2⟩
      exact h3.trans_lt (hmem u hu v hv t ht).1
    · rw [hout u v s hs hu, hout u v t ht hu]; exact hst
  refine ⟨hmono.orderIsoOfRightInverse _ (f v u) (hinv u hu v hv), ?_, fun t ht => hout u v t ht hu,
    fun t ht => hmem u hu v hv t ht⟩
  show f u v u = v
  simp only [f, not_le.2 hu.1, le_refl, ite_false, ite_true]
  have := (sub_pos.2 hu.1).ne'
  field_simp; ring

/-- A polynomial without roots between two points has the same sign at both points. -/
theorem ss_of_no_root {p : ℝ[X]} {a b : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Icc a b, p.eval t ≠ 0) :
    SS (p.eval a) (p.eval b) := by
  have hc : ContinuousOn (fun t => p.eval t) (Icc a b) := (Polynomial.continuous p).continuousOn
  have ha := h a (left_mem_Icc.2 hab)
  have hb := h b (right_mem_Icc.2 hab)
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
  · exact ⟨⟨fun h3 => absurd h3 (not_lt.2 h1.le), fun h3 => absurd h3 (not_lt.2 h2.le)⟩, ⟨fun _ => h2, fun _ => h1⟩⟩
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc hab hc (show (0:ℝ) ∈ Icc (p.eval a) (p.eval b) from ⟨h1.le, h2.le⟩)
    exact absurd h0 (h t ht)
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' hab hc (show (0:ℝ) ∈ Icc (p.eval b) (p.eval a) from ⟨h2.le, h1.le⟩)
    exact absurd h0 (h t ht)
  · exact ⟨⟨fun _ => h2, fun _ => h1⟩, ⟨fun h3 => absurd h3 (not_lt.2 h1.le), fun h3 => absurd h3 (not_lt.2 h2.le)⟩⟩

theorem ss_of_no_root' {p : ℝ[X]} {a b : ℝ} (h : ∀ t ∈ uIcc a b, p.eval t ≠ 0) :
    SS (p.eval a) (p.eval b) := by
  rcases le_total a b with hab | hab
  · exact ss_of_no_root hab fun t ht => h t (by rwa [uIcc_of_le hab])
  · exact (ss_of_no_root hab fun t ht => h t (by rwa [uIcc_of_ge hab])).symm

/-- On an interval in which the derivative of `p` has no root, `p` or `-p` is strictly increasing, and
so is the corresponding polynomial on the image. -/
theorem exists_monotone_sign {p p' : ℝ[X]} {φ : ℝ ≃o ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ t, SS ((derivative p).eval t) ((derivative p').eval (φ t)))
    (hroot : ∀ t ∈ Ioo a b, (derivative p).eval t ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ StrictMonoOn (fun t => σ * p.eval t) (Icc a b) ∧
      StrictMonoOn (fun t => σ * p'.eval t) (Icc (φ a) (φ b)) := by
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hsame : ∀ t ∈ Ioo a b, SS ((derivative p).eval ((a + b) / 2)) ((derivative p).eval t) := fun t ht =>
    ss_of_no_root' fun s hs => hroot s (ordConnected_Ioo.uIcc_subset hm ht hs)
  have hint : ∀ s ∈ Ioo (φ a) (φ b), ∃ t ∈ Ioo a b, φ t = s := fun s hs =>
    ⟨φ.symm s, ⟨by rw [← φ.symm_apply_apply a]; exact φ.symm.strictMono hs.1,
      by rw [← φ.symm_apply_apply b]; exact φ.symm.strictMono hs.2⟩, φ.apply_symm_apply s⟩
  have hder : ∀ (σ : ℝ) (r : ℝ[X]) (t : ℝ), HasDerivAt (fun t => σ * r.eval t) (σ * (derivative r).eval t) t :=
    fun σ r t => (r.hasDerivAt t).const_mul σ
  have key : ∀ σ : ℝ, 0 < σ * (derivative p).eval ((a + b) / 2) → (σ = 1 ∨ σ = -1) →
      StrictMonoOn (fun t => σ * p.eval t) (Icc a b) ∧ StrictMonoOn (fun t => σ * p'.eval t) (Icc (φ a) (φ b)) := by
    intro σ hσ hσ'
    have hpos : ∀ x y : ℝ, SS x y → 0 < σ * x → 0 < σ * y := by
      intro x y hxy h
      rcases hσ' with rfl | rfl
      · rw [one_mul] at h ⊢; exact hxy.1.1 h
      · rw [neg_one_mul, neg_pos] at h ⊢; exact hxy.2.1 h
    constructor
    · refine strictMonoOn_of_deriv_pos (convex_Icc a b)
        (fun t _ => (hder σ p t).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hder σ p t).deriv]
      exact hpos _ _ (hsame t ht) hσ
    · refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t _ => (hder σ p' t).continuousAt.continuousWithinAt) fun s hs => ?_
      rw [interior_Icc] at hs
      obtain ⟨t, ht, rfl⟩ := hint s hs
      rw [(hder σ p' (φ t)).deriv]
      exact hpos _ _ ((hsame t ht).trans (hd t)) hσ
  rcases lt_or_gt_of_ne (hroot _ hm) with h | h
  · exact ⟨-1, Or.inr rfl, key (-1) (by rw [neg_one_mul]; linarith) (Or.inr rfl)⟩
  · exact ⟨1, Or.inl rfl, key 1 (by rw [one_mul]; exact h) (Or.inl rfl)⟩

/-- The gap of a finite set that contains a given point. -/
theorem exists_gap {Z : Finset ℝ} {L R t : ℝ} (hL : L ∈ Z) (hR : R ∈ Z) (ht : t ∉ Z) (h1 : L < t) (h2 : t < R) :
    ∃ a ∈ Z, ∃ b ∈ Z, a < t ∧ t < b ∧ ∀ z ∈ Z, z ∉ Ioo a b := by
  classical
  have hA : (Z.filter (· < t)).Nonempty := ⟨L, Finset.mem_filter.2 ⟨hL, h1⟩⟩
  have hB : (Z.filter (t < ·)).Nonempty := ⟨R, Finset.mem_filter.2 ⟨hR, h2⟩⟩
  have ha := Finset.mem_filter.1 ((Z.filter (· < t)).max'_mem hA)
  have hb := Finset.mem_filter.1 ((Z.filter (t < ·)).min'_mem hB)
  refine ⟨_, ha.1, _, hb.1, ha.2, hb.2, fun z hz hzI => ?_⟩
  rcases lt_trichotomy z t with h | h | h
  · exact absurd ((Z.filter (· < t)).le_max' z (Finset.mem_filter.2 ⟨hz, h⟩)) (not_le.2 hzI.1)
  · exact ht (h ▸ hz)
  · exact absurd ((Z.filter (t < ·)).min'_le z (Finset.mem_filter.2 ⟨hz, h⟩)) (not_le.2 hzI.2)

/-- **Extension of a sign-preserving bijection by one polynomial.** -/
theorem extend_iso {ι : Type*} [Finite ι] {q q' : ι → ℝ[X]} {p p' : ℝ[X]} {φ : ℝ ≃o ℝ}
    (hq : ∀ i t, SS ((q i).eval t) ((q' i).eval (φ t))) {i₀ : ι} (hd : q i₀ = derivative p)
    (hd' : q' i₀ = derivative p') (hp0 : derivative p ≠ 0) (hp' : p' ≠ 0)
    (hz : ∀ i, q i ≠ 0 → ∀ z, (q i).eval z = 0 → SS (p.eval z) (p'.eval (φ z)))
    (htop : ∀ᶠ t in atTop, SS (p.eval t) (p'.eval (φ t)))
    (hbot : ∀ᶠ t in atBot, SS (p.eval t) (p'.eval (φ t))) :
    ∃ φ' : ℝ ≃o ℝ, (∀ i t, SS ((q i).eval t) ((q' i).eval (φ' t))) ∧ ∀ t, SS (p.eval t) (p'.eval (φ' t)) := by
  classical
  have := Fintype.ofFinite ι
  have hpne : p ≠ 0 := fun h => hp0 (by rw [h, derivative_zero])
  -- the critical points and two points far out
  let Z₀ : Finset ℝ := Finset.univ.biUnion fun i => (q i).roots.toFinset
  let N : Finset ℝ := Z₀ ∪ p.roots.toFinset ∪ p'.roots.toFinset.image φ.symm
  obtain ⟨L, hLss, hLN⟩ : ∃ L, SS (p.eval L) (p'.eval (φ L)) ∧ ∀ z ∈ N, L < z := by
    have h1 : ∀ᶠ t in atBot, ∀ z ∈ N, t < z := (Finset.eventually_all N).2 fun z _ => eventually_lt_atBot z
    exact (hbot.and h1).exists
  obtain ⟨R, hRss, hRN, hLR⟩ : ∃ R, SS (p.eval R) (p'.eval (φ R)) ∧ (∀ z ∈ N, z < R) ∧ L < R := by
    have h1 : ∀ᶠ t in atTop, ∀ z ∈ N, z < t := (Finset.eventually_all N).2 fun z _ => eventually_gt_atTop z
    obtain ⟨R, h2, h3, h4⟩ := (htop.and (h1.and (eventually_gt_atTop L))).exists
    exact ⟨R, h2, h3, h4⟩
  let Z : Finset ℝ := insert L (insert R Z₀)
  have hZL : L ∈ Z := Finset.mem_insert_self _ _
  have hZR : R ∈ Z := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hZq : ∀ i, q i ≠ 0 → ∀ z, (q i).eval z = 0 → z ∈ Z := fun i hi z h =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ i, by rw [Multiset.mem_toFinset, mem_roots hi]; exact h⟩))
  have hZss : ∀ z ∈ Z, SS (p.eval z) (p'.eval (φ z)) := by
    intro z hz'
    rcases Finset.mem_insert.1 hz' with rfl | hz'
    · exact hLss
    rcases Finset.mem_insert.1 hz' with rfl | hz'
    · exact hRss
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hz'
    rw [Multiset.mem_toFinset] at hi
    have hqi : q i ≠ 0 := fun h => by rw [h, roots_zero] at hi; simp at hi
    exact hz i hqi z ((mem_roots hqi).1 hi)
  have hproot : ∀ z, p.eval z = 0 → L < z ∧ z < R := fun z h => by
    have : z ∈ N := Finset.mem_union_left _ (Finset.mem_union_right _ (by
      rw [Multiset.mem_toFinset, mem_roots hpne]; exact h))
    exact ⟨hLN z this, hRN z this⟩
  have hp'root : ∀ s, p'.eval s = 0 → φ L < s ∧ s < φ R := fun s h => by
    have : φ.symm s ∈ N := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by
      rw [Multiset.mem_toFinset, mem_roots hp']; exact h))
    exact ⟨by rw [← φ.apply_symm_apply s]; exact φ.strictMono (hLN _ this),
      by rw [← φ.apply_symm_apply s]; exact φ.strictMono (hRN _ this)⟩
  -- monotonicity on the gaps
  have hgapmono : ∀ a ∈ Z, ∀ b ∈ Z, a < b → (∀ z ∈ Z, z ∉ Ioo a b) → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      StrictMonoOn (fun t => σ * p.eval t) (Icc a b) ∧ StrictMonoOn (fun t => σ * p'.eval t) (Icc (φ a) (φ b)) := by
    intro a _ b _ hab hgap
    refine exists_monotone_sign hab (fun t => by have := hq i₀ t; rwa [hd, hd'] at this) fun t ht h => ?_
    exact hgap t (hZq i₀ (by rwa [hd]) t (by rwa [hd])) ht
  have hsgn : ∀ {σ x y : ℝ}, (σ = 1 ∨ σ = -1) → SS x y → (0 < σ * x ↔ 0 < σ * y) ∧ (σ * x < 0 ↔ σ * y < 0) := by
    intro σ x y hσ h
    rcases hσ with rfl | rfl
    · rw [one_mul, one_mul]; exact h
    · rw [neg_one_mul, neg_one_mul, neg_pos, neg_pos, neg_lt_zero, neg_lt_zero]; exact ⟨h.2, h.1⟩
  -- treat the roots of `p` one after the other
  have hstep : ∀ W : Finset ℝ, (∀ w ∈ W, p.eval w = 0) → ∃ φ' : ℝ ≃o ℝ,
      (∀ i t, SS ((q i).eval t) ((q' i).eval (φ' t))) ∧ (∀ z ∈ Z, φ' z = φ z) ∧ ∀ w ∈ W, p'.eval (φ' w) = 0 := by
    intro W
    induction W using Finset.induction_on with
    | empty => exact fun _ => ⟨φ, hq, fun _ _ => rfl, by simp⟩
    | insert c W hc ih =>
      intro hW
      obtain ⟨φ₁, h1, h2, h3⟩ := ih fun w hw => hW w (Finset.mem_insert_of_mem hw)
      have hpc : p.eval c = 0 := hW c (Finset.mem_insert_self _ _)
      by_cases hcZ : c ∈ Z
      · refine ⟨φ₁, h1, h2, fun w hw => ?_⟩
        rcases Finset.mem_insert.1 hw with rfl | hw
        · rw [h2 w hcZ]; exact (hZss w hcZ).eq_zero_iff.1 hpc
        · exact h3 w hw
      obtain ⟨a, ha, b, hb, hac, hcb, hgap⟩ := exists_gap hZL hZR hcZ (hproot c hpc).1 (hproot c hpc).2
      obtain ⟨σ, hσ, hm1, hm2⟩ := hgapmono a ha b hb (hac.trans hcb) hgap
      have hab := hac.trans hcb
      have hφab := φ.strictMono hab
      -- a root of `p'` in the image of the gap
      have e1 : σ * p.eval a < 0 := by
        have := hm1 (left_mem_Icc.2 hab.le) ⟨hac.le, hcb.le⟩ hac
        simpa [hpc] using this
      have e2 : 0 < σ * p.eval b := by
        have := hm1 ⟨hac.le, hcb.le⟩ (right_mem_Icc.2 hab.le) hcb
        simpa [hpc] using this
      have e3 := ((hsgn hσ (hZss a ha)).2).1 e1
      have e4 := ((hsgn hσ (hZss b hb)).1).1 e2
      obtain ⟨v, hv, hv0⟩ : ∃ v ∈ Ioo (φ a) (φ b), σ * p'.eval v = 0 :=
        intermediate_value_Ioo hφab.le ((Polynomial.continuous p').continuousOn.const_smul σ) ⟨e3, e4⟩
      have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      have hpv : p'.eval v = 0 := (mul_eq_zero.1 hv0).resolve_left hσ0
      have hu : φ₁ c ∈ Ioo (φ a) (φ b) := by
        rw [← h2 a ha, ← h2 b hb]; exact ⟨φ₁.strictMono hac, φ₁.strictMono hcb⟩
      obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := exists_bump hu hv
      have hpre : ∀ t, φ₁ t ∈ Ioo (φ a) (φ b) ↔ t ∈ Ioo a b := fun t => by
        rw [← h2 a ha, ← h2 b hb, mem_Ioo, mem_Ioo, φ₁.lt_iff_lt, φ₁.lt_iff_lt]
      refine ⟨φ₁.trans ψ, fun i t => ?_, fun z hz' => ?_, fun w hw => ?_⟩
      · show SS ((q i).eval t) ((q' i).eval (ψ (φ₁ t)))
        by_cases ht : φ₁ t ∈ Ioo (φ a) (φ b)
        swap
        · rw [hψ2 _ ht]; exact h1 i t
        -- another point of the same gap
        have h4 := hψ3 _ ht
        obtain ⟨t₁, ht₁⟩ := φ₁.surjective (ψ (φ₁ t))
        rw [← ht₁] at h4 ⊢
        have h5 := (hpre t₁).1 h4
        have h6 := (hpre t).1 ht
        refine SS.trans ?_ (h1 i t₁)
        by_cases hqi : q i = 0
        · rw [hqi]; simp only [eval_zero]; exact SS.refl 0
        · exact ss_of_no_root' fun s hs h => hgap s (hZq i hqi s h) (ordConnected_Ioo.uIcc_subset h6 h5 hs)
      · show ψ (φ₁ z) = φ z
        rw [hψ2 _ fun h => hgap z hz' ((hpre z).1 h), h2 z hz']
      · show p'.eval (ψ (φ₁ w)) = 0
        rcases Finset.mem_insert.1 hw with rfl | hw
        · rw [hψ1]; exact hpv
        · by_cases hwI : φ₁ w ∈ Ioo (φ a) (φ b)
          · -- `w` would be a second root in the gap
            have h4 := (hpre w).1 hwI
            have h5 : w = c := hm1.injOn ⟨h4.1.le, h4.2.le⟩ ⟨hac.le, hcb.le⟩ (by
              show σ * p.eval w = σ * p.eval c
              rw [hW w (Finset.mem_insert_of_mem hw), hpc])
            exact absurd (h5 ▸ hw) hc
          · rw [hψ2 _ hwI]; exact h3 w hw
  obtain ⟨φ', h1, h2, h3⟩ := hstep p.roots.toFinset fun w hw => by
    rw [Multiset.mem_toFinset, mem_roots hpne] at hw; exact hw
  have h3' : ∀ w, p.eval w = 0 → p'.eval (φ' w) = 0 := fun w hw =>
    h3 w (by rw [Multiset.mem_toFinset, mem_roots hpne]; exact hw)
  refine ⟨φ', h1, fun t => ?_⟩
  by_cases htZ : t ∈ Z
  · rw [h2 t htZ]; exact hZss t htZ
  rcases lt_or_ge t L with htL | htL
  · -- to the left of all roots
    have e1 : SS (p.eval t) (p.eval L) := ss_of_no_root htL.le fun s hs h => absurd (hproot s h).1 (not_lt.2 hs.2)
    have e2 : SS (p'.eval (φ' t)) (p'.eval (φ L)) := by
      rw [← h2 L hZL]
      refine ss_of_no_root (φ'.monotone htL.le) fun s hs h => absurd (hp'root s h).1 (not_lt.2 ?_)
      rw [← h2 L hZL]; exact hs.2
    exact e1.trans (hLss.trans e2.symm)
  rcases lt_or_ge R t with htR | htR
  · have e1 : SS (p.eval R) (p.eval t) := ss_of_no_root htR.le fun s hs h => absurd (hproot s h).2 (not_lt.2 hs.1)
    have e2 : SS (p'.eval (φ R)) (p'.eval (φ' t)) := by
      rw [← h2 R hZR]
      refine ss_of_no_root (φ'.monotone htR.le) fun s hs h => absurd (hp'root s h).2 (not_lt.2 ?_)
      rw [← h2 R hZR]; exact hs.1
    exact e1.symm.trans (hRss.trans e2)
  have htL' : L < t := lt_of_le_of_ne htL fun h => htZ (h ▸ hZL)
  have htR' : t < R := lt_of_le_of_ne htR fun h => htZ (h ▸ hZR)
  obtain ⟨a, ha, b, hb, hat, htb, hgap⟩ := exists_gap hZL hZR htZ htL' htR'
  obtain ⟨σ, hσ, hm1, hm2⟩ := hgapmono a ha b hb (hat.trans htb) hgap
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hab := hat.trans htb
  have hφt : φ' t ∈ Ioo (φ a) (φ b) := by
    rw [← h2 a ha, ← h2 b hb]; exact ⟨φ'.strictMono hat, φ'.strictMono htb⟩
  have hmemt : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have hmem' : φ' t ∈ Icc (φ a) (φ b) := ⟨hφt.1.le, hφt.2.le⟩
  have hφab : φ a ≤ φ b := φ.monotone hab.le
  -- the two implications, with the sign `σ`
  have k1 : 0 < σ * p.eval t → 0 < σ * p'.eval (φ' t) := by
    intro h
    rcases lt_or_ge (σ * p.eval a) 0 with h4 | h4
    · obtain ⟨c, hc, hc0⟩ : ∃ c ∈ Ioo a t, σ * p.eval c = 0 :=
        intermediate_value_Ioo hat.le ((Polynomial.continuous p).continuousOn.const_smul σ) ⟨h4, h⟩
      have hc1 := h3' c ((mul_eq_zero.1 hc0).resolve_left hσ0)
      have hc2 : φ' c ∈ Icc (φ a) (φ b) := by
        rw [← h2 a ha, ← h2 b hb]; exact ⟨φ'.monotone hc.1.le, φ'.monotone (hc.2.le.trans htb.le)⟩
      have := hm2 hc2 hmem' (φ'.strictMono hc.2)
      simpa [hc1] using this
    · have h5 : 0 ≤ σ * p'.eval (φ a) := not_lt.1 fun h6 => absurd (((hsgn hσ (hZss a ha)).2).2 h6) (not_lt.2 h4)
      exact h5.trans_lt (hm2 (left_mem_Icc.2 hφab) hmem' hφt.1)
  have k2 : σ * p.eval t < 0 → σ * p'.eval (φ' t) < 0 := by
    intro h
    rcases lt_or_ge 0 (σ * p.eval b) with h4 | h4
    · obtain ⟨c, hc, hc0⟩ : ∃ c ∈ Ioo t b, σ * p.eval c = 0 :=
        intermediate_value_Ioo htb.le ((Polynomial.continuous p).continuousOn.const_smul σ) ⟨h, h4⟩
      have hc1 := h3' c ((mul_eq_zero.1 hc0).resolve_left hσ0)
      have hc2 : φ' c ∈ Icc (φ a) (φ b) := by
        rw [← h2 a ha, ← h2 b hb]; exact ⟨φ'.monotone (hat.le.trans hc.1.le), φ'.monotone hc.2.le⟩
      have := hm2 hmem' hc2 (φ'.strictMono hc.1)
      simpa [hc1] using this
    · have h5 : σ * p'.eval (φ b) ≤ 0 := not_lt.1 fun h6 => absurd (((hsgn hσ (hZss b hb)).1).2 h6) (not_lt.2 h4)
      exact (hm2 hmem' (right_mem_Icc.2 hφab) hφt.2).trans_le h5
  have k3 : σ * p.eval t = 0 → σ * p'.eval (φ' t) = 0 := fun h => by
    rw [h3' t ((mul_eq_zero.1 h).resolve_left hσ0), mul_zero]
  have k4 : SS (σ * p.eval t) (σ * p'.eval (φ' t)) := by
    rcases lt_trichotomy (σ * p.eval t) 0 with h | h | h
    · have := k2 h; exact ⟨⟨fun h' => absurd h (not_lt.2 h'.le), fun h' => absurd this (not_lt.2 h'.le)⟩, ⟨fun _ => this, fun _ => h⟩⟩
    · rw [h, k3 h]; exact SS.refl 0
    · have := k1 h; exact ⟨⟨fun _ => this, fun _ => h⟩, ⟨fun h' => absurd h (not_lt.2 h'.le), fun h' => absurd this (not_lt.2 h'.le)⟩⟩
  have k5 := hsgn hσ k4
  have hσσ : ∀ x, σ * (σ * x) = x := fun x => by rcases hσ with rfl | rfl <;> ring
  rw [hσσ, hσσ] at k5
  exact k5

end LinearFlow
