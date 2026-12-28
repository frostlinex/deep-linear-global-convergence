module

public import LinearFlow.Jets.Differential

/-!
# Lemma 4.1, the recursion (4.7)-(4.9)
-/

@[expose] public section


open Set Filter Topology Finset Asymptotics WithLp
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

local notation "E" n => EuclideanSpace ℝ (Fin n)

theorem isLittleO_fsum {T ι : Type*} {l : Filter T} {g : T → ℝ} (t : Finset ι) {f : ι → T → ℝ}
    (h : ∀ i ∈ t, f i =o[l] g) : (fun p => ∑ i ∈ t, f i p) =o[l] g := by
  have h1 := IsLittleO.sum h
  refine h1.congr_left fun p => ?_
  simp

/-- The relations of `SpectralTail.jet_relations` at one time for all vectors. -/
def JetRel {n : ℕ} (m : ℕ) (L : ℕ → ℝ → (E n) →L[ℝ] (E n)) (R : Fin n → ℝ → E n)
    (lam : Fin n → ℝ → ℝ) (Z : ℝ → (E n) → ℕ → Fin n → ℝ) (s : ℝ) : Prop :=
  ∀ v, (∀ a, Z s v 0 a = ⟪R a s, v⟫) ∧
      (∀ j < m + 1, ∀ a, Z s v (j + 1) a =
        ∑ l ∈ range (j + 1), (j.choose l : ℝ) * iteratedDeriv l (lam a) s * Z s v (j - l) a +
        ∑ b, ∑ l ∈ range (j + 1),
          (j.choose l : ℝ) * iteratedDeriv l (frameSpeed R a b) s * Z s v (j - l) b) ∧
      (∀ j ≤ m + 1, ∀ i, L j s v i = ∑ a, ∑ l ∈ range (j + 1),
          (j.choose l : ℝ) * iteratedDeriv l (fun s => R a s i) s * Z s v (j - l) a)

section
variable {n m : ℕ} (Z : ℝ → (E n) → ℕ → Fin n → ℝ) (blk : Fin n → ℕ)

/-- `ζ_{j,a} = ζ_a^{(j)} / α_j`. -/
def zz (j : ℕ) (a : Fin n) (p : Param n) : ℝ := Z p.s p.ξ j a / divs p.μ j

/-- `ζ_a^{(j+1)} / α_j`, the left side of (4.7). -/
def ww (j : ℕ) (a : Fin n) (p : Param n) : ℝ := Z p.s p.ξ (j + 1) a / divs p.μ j

/-- The normalization: the sum of all `|ζ_{j,a}|` with `j ≤ m`. -/
def nn (m : ℕ) (p : Param n) : ℝ := ∑ j ∈ range (m + 1), ∑ a, |zz Z j a p|

/-- The diagonal entries `ζ_{i,i}`. -/
def dd (p : Param n) : ℝ := ∑ a, |zz Z (blk a) a p|

theorem nn_nonneg (p : Param n) : 0 ≤ nn Z m p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem dd_nonneg (p : Param n) : 0 ≤ dd Z blk p := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_zz_le {j : ℕ} (hj : j ≤ m) (a : Fin n) (p : Param n) : |zz Z j a p| ≤ nn Z m p := by
  have h1 : |zz Z j a p| ≤ ∑ a, |zz Z j a p| :=
    Finset.single_le_sum (f := fun a => |zz Z j a p|) (fun _ _ => abs_nonneg _) (mem_univ a)
  refine h1.trans ?_
  exact Finset.single_le_sum (f := fun j => ∑ a, |zz Z j a p|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (by simpa [Finset.mem_range] using Nat.lt_succ_of_le hj)

theorem zz_isBigO {l : Filter (Param n)} {j : ℕ} (hj : j ≤ m) (a : Fin n) :
    zz Z j a =O[l] nn Z m :=
  IsBigO.of_bound 1 (Eventually.of_forall fun p => by
    simpa [abs_of_nonneg (nn_nonneg Z p)] using abs_zz_le Z hj a p)

end

namespace SpectralTail

variable {n m : ℕ} {L : ℕ → ℝ → (E n) →L[ℝ] (E n)} {J : ℝ → (E n) →L[ℝ] (E n)}
    {R : Fin n → ℝ → E n} {lam : Fin n → ℝ → ℝ} {blk : Fin n → ℕ} {sc : ℕ → ℝ → ℝ}
    {Rs : Fin n → E n} {As : Fin n → ℝ} {Z : ℝ → (E n) → ℕ → Fin n → ℝ}

local notation "𝓛" => tailFilter m sc Rs As

theorem mu_ge (H : SpectralTail n m L J R lam blk sc Rs As) :
    ∀ᶠ p in 𝓛, ∀ i < m, 1 ≤ sc i p.s ∧ sc i p.s ≤ p.μ i ∧ p.μ i ≤ 2 * sc i p.s := by
  have h1 : ∀ᶠ s in atTop, ∀ i ∈ range m, 1 ≤ sc i s :=
    (Finset.eventually_all _).2 fun i hi => H.sc_ge i (by simp at hi; omega)
  filter_upwards [tailFilter_s.eventually h1, tailFilter_adm] with p h1 h2 i hi
  exact ⟨h1 i (by simpa using hi), h2 i hi⟩

theorem divs_ge (H : SpectralTail n m L J R lam blk sc Rs As) :
    ∀ᶠ p in 𝓛, (∀ j ≤ m, 1 ≤ divs p.μ j) ∧ ∀ j ≤ m, ∀ k ≤ j, divs p.μ k ≤ divs p.μ j := by
  filter_upwards [H.mu_ge] with p hp
  have h1 : ∀ j ≤ m, 1 ≤ divs p.μ j := by
    intro j
    induction j with
    | zero => intro _; simp [divs]
    | succ j ih =>
      intro hj
      have h2 := ih (by omega)
      have h3 := hp j (by omega)
      rw [divs, prod_range_succ]
      exact one_le_mul_of_one_le_of_one_le h2 (h3.1.trans h3.2.1)
  refine ⟨h1, fun j hj k hk => ?_⟩
  induction j, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ j hkj ih =>
    refine (ih (by omega)).trans ?_
    have h2 := h1 j (by omega)
    have h3 := hp j (by omega)
    rw [show divs p.μ (j + 1) = divs p.μ j * p.μ j from prod_range_succ _ _]
    exact le_mul_of_one_le_right (by linarith) (h3.1.trans h3.2.1)

theorem ratio_isBigO (H : SpectralTail n m L J R lam blk sc Rs As) {j k : ℕ} (hj : j ≤ m)
    (hk : k ≤ j) (c : ℝ) :
    (fun p : Param n => c * (divs p.μ k / divs p.μ j)) =O[𝓛] fun _ => (1 : ℝ) := by
  refine IsBigO.of_bound |c| ?_
  filter_upwards [H.divs_ge] with p hp
  have h1 := hp.1 j hj
  have h2 := hp.1 k (hk.trans hj)
  have h3 : divs p.μ k / divs p.μ j ≤ 1 := (div_le_one (by linarith)).2 (hp.2 j hj k hk)
  have h4 : 0 ≤ divs p.μ k / divs p.μ j := by positivity
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h4]
  simpa using mul_le_mul_of_nonneg_left h3 (abs_nonneg c)

/-- `1/a_i` is bounded and `N = O(a_i N)`. -/
theorem one_isBigO_sc (H : SpectralTail n m L J R lam blk sc Rs As) {i : ℕ} (hi : i ≤ m) :
    (fun _ : Param n => (1:ℝ)) =O[𝓛] fun p => sc i p.s := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [tailFilter_s.eventually (H.sc_ge i hi)] with p hp
  rw [norm_one, one_mul]
  exact hp.trans (le_abs_self _)

/-- Equation (4.7) divided by `α_j`, with the remainder caused by the rotation of the frame. -/
def errTerm (R : Fin n → ℝ → E n) (Z : ℝ → (E n) → ℕ → Fin n → ℝ) (j : ℕ) (a : Fin n)
    (p : Param n) : ℝ :=
  ∑ b, ∑ l ∈ range (j + 1), (j.choose l : ℝ) * (divs p.μ (j - l) / divs p.μ j) *
    iteratedDeriv l (frameSpeed R a b) p.s * zz Z (j - l) b p

theorem errTerm_isLittleO (H : SpectralTail n m L J R lam blk sc Rs As) {j : ℕ} (hj : j ≤ m)
    (a : Fin n) : errTerm R Z j a =o[𝓛] nn Z m := by
  refine isLittleO_fsum _ fun b _ => isLittleO_fsum _ fun l hl => ?_
  have hl' : l ≤ j := by simp at hl; omega
  have h1 := H.ratio_isBigO hj (Nat.sub_le j l) (j.choose l : ℝ)
  have h2 : (fun p : Param n => iteratedDeriv l (frameSpeed R a b) p.s) =o[𝓛] fun _ => (1:ℝ) :=
    (isLittleO_one_iff ℝ).2 ((H.frameSpeed_lim a b l).comp tailFilter_s)
  have h3 : zz Z (j - l) b =O[𝓛] nn Z m := zz_isBigO Z (by omega) b
  simpa using (h1.mul_isLittleO h2).mul_isBigO h3

/-- Equation (4.7). -/
theorem recursion (H : SpectralTail n m L J R lam blk sc Rs As)
    (hZ : ∀ᶠ s in atTop, JetRel m L R lam Z s) {j : ℕ} (hj : j ≤ m) (a : Fin n) :
    ∀ᶠ p in 𝓛, ww Z j a p = ∑ l ∈ range (j + 1), (j.choose l : ℝ) *
      (divs p.μ (j - l) / divs p.μ j) * iteratedDeriv l (lam a) p.s * zz Z (j - l) a p +
      errTerm R Z j a p := by
  filter_upwards [tailFilter_s.eventually hZ, H.divs_ge] with p hp hd
  have h0 : ∀ k ≤ m, divs p.μ k ≠ 0 := fun k hk => by have := hd.1 k hk; positivity
  have h1 := (hp p.ξ).2.1 j (by omega) a
  rw [ww, h1, add_div, Finset.sum_div, Finset.sum_div, errTerm]
  congr 1
  · refine Finset.sum_congr rfl fun l hl => ?_
    have := h0 (j - l) (by omega)
    have := h0 j hj
    rw [zz]
    field_simp
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l hl => ?_
    have := h0 (j - l) (by omega)
    have := h0 j hj
    rw [zz]
    field_simp

/-- For `j < m` the left side of (4.7) is `μ_{j+1} ζ_{j+1}`. -/
theorem ww_eq (H : SpectralTail n m L J R lam blk sc Rs As) {j : ℕ} (hj : j < m) (a : Fin n) :
    ∀ᶠ p in 𝓛, ww Z j a p = p.μ j * zz Z (j + 1) a p := by
  filter_upwards [H.divs_ge, H.mu_ge] with p hd hμ
  have h1 := hd.1 j hj.le
  have h2 := hμ j hj
  have h3 : p.μ j ≠ 0 := by linarith [h2.1, h2.2.1]
  have h4 : divs p.μ j ≠ 0 := by linarith
  rw [ww, zz, show divs p.μ (j + 1) = divs p.μ j * p.μ j from prod_range_succ _ _]
  field_simp

theorem mu_isBigO (H : SpectralTail n m L J R lam blk sc Rs As) {j : ℕ} (hj : j < m) :
    (fun p : Param n => p.μ j) =O[𝓛] fun p => sc j p.s := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [H.mu_ge] with p hμ
  have h2 := hμ j hj
  rw [Real.norm_of_nonneg (by linarith [h2.1, h2.2.1]), Real.norm_of_nonneg (by linarith [h2.1])]
  exact h2.2.2

theorem lam_comp (H : SpectralTail n m L J R lam blk sc Rs As) (a : Fin n) (l : ℕ) :
    (fun p : Param n => iteratedDeriv l (lam a) p.s) =O[𝓛] fun p => sc (blk a) p.s :=
  (H.lam_bigO a l).comp_tendsto tailFilter_s

theorem sc_comp_O (H : SpectralTail n m L J R lam blk sc Rs As) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    (fun p : Param n => sc i p.s) =O[𝓛] fun p => sc j p.s :=
  (H.sc_isBigO hij hj).comp_tendsto tailFilter_s

theorem sc_comp_o (H : SpectralTail n m L J R lam blk sc Rs As) {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    (fun p : Param n => sc i p.s) =o[𝓛] fun p => sc j p.s :=
  (H.sc_isLittleO hij hj).comp_tendsto tailFilter_s

/-- `N = O(a_i N)`. -/
theorem nn_isBigO (H : SpectralTail n m L J R lam blk sc Rs As) {i : ℕ} (hi : i ≤ m) :
    nn Z m =O[𝓛] fun p => sc i p.s * nn Z m p := by
  simpa using (H.one_isBigO_sc hi).mul (isBigO_refl (nn Z m) _)

/-- First claim in (4.8): `ζ_{j,i} = o(1)` for `j < i`. -/
theorem small (H : SpectralTail n m L J R lam blk sc Rs As)
    (hZ : ∀ᶠ s in atTop, JetRel m L R lam Z s) (a : Fin n) :
    ∀ j < blk a, zz Z j a =o[𝓛] nn Z m := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hbm := H.blk_le a
    have hjm : j < m := by omega
    -- `Λ ζ_j` is small compared with `a_i N`
    have h1 : (fun p : Param n => lam a p.s * zz Z j a p) =o[𝓛] fun p => sc (blk a) p.s * nn Z m p := by
      have e1 : ∀ᶠ p in 𝓛, lam a p.s * zz Z j a p = p.μ j * zz Z (j + 1) a p -
          (∑ l ∈ range j, (j.choose (l + 1) : ℝ) * (divs p.μ (j - (l + 1)) / divs p.μ j) *
            iteratedDeriv (l + 1) (lam a) p.s * zz Z (j - (l + 1)) a p) - errTerm R Z j a p := by
        filter_upwards [H.recursion hZ hjm.le a, H.ww_eq hjm a, H.divs_ge] with p h1 h2 h3
        have h4 : divs p.μ j ≠ 0 := by linarith [h3.1 j hjm.le]
        rw [h2, Finset.sum_range_succ'] at h1
        simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, div_self h4, one_mul,
          iteratedDeriv_zero] at h1
        linarith
      refine IsLittleO.congr' ?_ (EventuallyEq.symm e1) EventuallyEq.rfl
      refine IsLittleO.sub (IsLittleO.sub ?_ (isLittleO_fsum _ fun l hl => ?_)) ?_
      · exact ((H.mu_isBigO hjm).trans_isLittleO (H.sc_comp_o hj hbm)).mul_isBigO
          (zz_isBigO Z hjm a)
      · have hl' : l < j := by simpa using hl
        have h2 := H.ratio_isBigO hjm.le (Nat.sub_le j (l + 1)) (j.choose (l + 1) : ℝ)
        have h3 := ih (j - (l + 1)) (by omega) (by omega)
        simpa using (h2.mul (H.lam_comp a (l + 1))).mul_isLittleO h3
      · exact (H.errTerm_isLittleO hjm.le a).trans_isBigO (H.nn_isBigO hbm)
    -- divide by `Λ`
    have hne : As a ≠ 0 := H.As_ne a (by omega)
    have h2 : Tendsto (fun p : Param n => lam a p.s / sc (blk a) p.s) 𝓛 (𝓝 (As a)) :=
      (H.lam_lim a).comp tailFilter_s
    have h3 : (fun p : Param n => (lam a p.s / sc (blk a) p.s)⁻¹) =O[𝓛] fun _ => (1:ℝ) :=
      (h2.inv₀ hne).isBigO_one ℝ
    have h4 := h3.mul_isLittleO ((isBigO_refl (fun p : Param n => (sc (blk a) p.s)⁻¹) 𝓛).mul_isLittleO h1)
    refine h4.congr' ?_ ?_
    · filter_upwards [h2.eventually_ne hne, tailFilter_s.eventually (H.sc_ge _ hbm)] with p h5 h6
      have h7 : sc (blk a) p.s ≠ 0 := by positivity
      have h8 : lam a p.s ≠ 0 := fun h => h5 (by simp [h])
      field_simp
    · filter_upwards [tailFilter_s.eventually (H.sc_ge _ hbm)] with p h6
      have h7 : sc (blk a) p.s ≠ 0 := by positivity
      field_simp

/-- Second claim in (4.8): `|ζ_{j,i}| ≤ C |ζ_{i,i}| + o(1)` for `j ≥ i`. -/
theorem controlled (H : SpectralTail n m L J R lam blk sc Rs As)
    (hZ : ∀ᶠ s in atTop, JetRel m L R lam Z s) (a : Fin n) :
    ∀ j ≤ m, Ctrl 𝓛 (dd Z blk) (nn Z m) (zz Z j a) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjm
    have hN := nn_nonneg (m := m) Z
    rcases lt_trichotomy j (blk a) with hj | hj | hj
    · exact Ctrl.of_isLittleO hN (H.small hZ a j hj)
    · refine Ctrl.of_le hN fun p => ?_
      rw [hj]
      exact Finset.single_le_sum (f := fun a => |zz Z (blk a) a p|) (fun _ _ => abs_nonneg _)
        (mem_univ a)
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hkm : k < m := by omega
      -- `1/μ_{k+1}` times the right side of (4.7)
      have hinv : (fun p : Param n => (p.μ k)⁻¹) =O[𝓛] fun p => (sc k p.s)⁻¹ := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [H.mu_ge] with p hμ
        have h2 := hμ k hkm
        rw [one_mul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith [h2.1, h2.2.1])),
          Real.norm_of_nonneg (inv_nonneg.2 (by linarith [h2.1]))]
        exact inv_anti₀ (by linarith [h2.1]) h2.2.1
      have hsc : (fun p : Param n => sc (blk a) p.s) =O[𝓛] fun p => sc k p.s :=
        H.sc_comp_O (by omega) hkm.le
      have hone : ∀ l, (fun p : Param n => (p.μ k)⁻¹ * iteratedDeriv l (lam a) p.s) =O[𝓛]
          fun _ => (1:ℝ) := fun l => by
        refine (hinv.mul ((H.lam_comp a l).trans hsc)).congr' EventuallyEq.rfl ?_
        filter_upwards [tailFilter_s.eventually (H.sc_ge k hkm.le)] with p h6
        exact inv_mul_cancel₀ (by positivity)
      have hinv1 : (fun p : Param n => (p.μ k)⁻¹) =O[𝓛] fun _ => (1:ℝ) := by
        refine hinv.trans (IsBigO.of_bound 1 ?_)
        filter_upwards [tailFilter_s.eventually (H.sc_ge k hkm.le)] with p h6
        rw [norm_inv, norm_one, one_mul]
        exact inv_le_one_of_one_le₀ (h6.trans (le_abs_self _))
      have e1 : (fun p : Param n => (∑ l ∈ range (k + 1),
          ((k.choose l : ℝ) * (divs p.μ (k - l) / divs p.μ k) *
            ((p.μ k)⁻¹ * iteratedDeriv l (lam a) p.s)) * zz Z (k - l) a p) +
          (p.μ k)⁻¹ * errTerm R Z k a p) =ᶠ[𝓛] zz Z (k + 1) a := by
        filter_upwards [H.recursion hZ hkm.le a, H.ww_eq hkm a, H.mu_ge] with p h1 h2 h3
        have h4 : p.μ k ≠ 0 := by linarith [(h3 k hkm).1, (h3 k hkm).2.1]
        have h5 : zz Z (k + 1) a p = (p.μ k)⁻¹ * ww Z k a p := by rw [h2]; field_simp
        rw [h5, h1, mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun l _ => by ring
      refine Ctrl.congr (Ctrl.add (Ctrl.sum _ hN fun l hl => ?_) ?_) e1
      · have hl' : l ≤ k := by simp at hl; omega
        refine Ctrl.mul_bounded (ih (k - l) (by omega) (by omega)) ?_
        simpa using (H.ratio_isBigO hkm.le (Nat.sub_le k l) (k.choose l : ℝ)).mul (hone l)
      · exact Ctrl.of_isLittleO hN (by
          simpa using hinv1.mul_isLittleO (H.errTerm_isLittleO (Z := Z) hkm.le a))

/-- The normalization is dominated by the diagonal entries. -/
theorem nn_isBigO_dd (H : SpectralTail n m L J R lam blk sc Rs As)
    (hZ : ∀ᶠ s in atTop, JetRel m L R lam Z s) : nn Z m =O[𝓛] dd Z blk := by
  have hN := nn_nonneg (m := m) Z
  refine Ctrl.absorb hN ?_
  refine Ctrl.sum _ hN fun j hj => Ctrl.sum _ hN fun a _ => ?_
  obtain ⟨C, hC, h⟩ := H.controlled hZ a j (by simp at hj; omega)
  exact ⟨C, hC, fun ε hε => (h ε hε).mono fun p hp => by rwa [abs_abs]⟩

end SpectralTail
end LinearFlow
