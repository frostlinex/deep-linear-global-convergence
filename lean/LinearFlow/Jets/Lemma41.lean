module

public import LinearFlow.Jets.Estimate

/-!
# Lemma 4.1, conclusion
-/

@[expose] public section


open Set Filter Topology Finset Asymptotics WithLp
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The part of a vector in block `i`; the other coordinates are replaced by `0`. -/
def blockPart {n : ℕ} (blk : Fin n → ℕ) (i : ℕ) (v : E n) : E n :=
  toLp 2 fun a => if blk a = i then v a else 0

/-- The vector `U_0 y_0`. -/
def zeroPart {n : ℕ} (blk : Fin n → ℕ) (U : Fin n → E n) (y : E n) : E n :=
  ∑ a, if blk a = 0 then y a • U a else 0

/-- The vector with blocks `A_i y_i`. -/
def diagMul {n : ℕ} (A : Fin n → ℝ) (y : E n) : E n := toLp 2 fun a => A a * y a

/-- The two inequalities (4.6) for one direction `ξ`, with `y = y[ξ]`, `w = w[ξ]`. -/
structure DiffEst {n : ℕ} (η : ℝ) (m : ℕ) (blk : Fin n → ℕ) (a : ℕ → ℝ) (A : Fin n → ℝ)
    (U : Fin n → E n) (ξ y w : E n) : Prop where
  space : ‖ξ - zeroPart blk U y‖ ≤ η * ‖y‖
  block : ∀ i ≤ m, ‖blockPart blk i (w - a i • diagMul A y)‖ ≤ η * a i * ‖y‖

theorem blockPart_apply {n : ℕ} (blk : Fin n → ℕ) (i : ℕ) (v : E n) (a : Fin n) :
    blockPart blk i v a = if blk a = i then v a else 0 := rfl

/-- The Euclidean norm is at most the sum of the moduli of the coordinates. -/
theorem norm_le_sum_abs {n : ℕ} (v : E n) : ‖v‖ ≤ ∑ a, |v a| := by
  have h1 : v = ∑ a, v a • EuclideanSpace.single a (1:ℝ) := by
    have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
    simpa using this.symm
  calc ‖v‖ = ‖∑ a, v a • EuclideanSpace.single a (1:ℝ)‖ := by rw [← h1]
    _ ≤ ∑ a, ‖v a • EuclideanSpace.single a (1:ℝ)‖ := norm_sum_le _ _
    _ = ∑ a, |v a| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_smul]; simp

theorem isBigO_fsum {T ι : Type*} {l : Filter T} {g : T → ℝ} (t : Finset ι) {f : ι → T → ℝ}
    (h : ∀ i ∈ t, f i =O[l] g) : (fun p => ∑ i ∈ t, f i p) =O[l] g := by
  have h1 := IsBigO.sum h
  refine h1.congr_left fun p => ?_
  simp

namespace SpectralTail

variable {n m : ℕ} {L : ℕ → ℝ → (E n) →L[ℝ] (E n)} {J : ℝ → (E n) →L[ℝ] (E n)}
    {R : Fin n → ℝ → E n} {lam : Fin n → ℝ → ℝ} {blk : Fin n → ℕ} {sc : ℕ → ℝ → ℝ}
    {Rs : Fin n → E n} {As : Fin n → ℝ} {Z : ℝ → (E n) → ℕ → Fin n → ℝ}

local notation "𝓛" => tailFilter m sc Rs As

theorem R_coord_bounded (H : SpectralTail n m L J R lam blk sc Rs As) (a i : Fin n) (l : ℕ) :
    (fun p : Param n => iteratedDeriv l (fun s => R a s i) p.s) =O[𝓛] fun _ => (1:ℝ) := by
  obtain ⟨c, hc⟩ := H.R_deriv_lim a i l
  exact (hc.comp tailFilter_s).isBigO_one ℝ

/-- `ξ^{(j)}/α_j = R ζ_{j,•} + o(1)` for `j ≤ m`. -/
theorem jet_coord (H : SpectralTail n m L J R lam blk sc Rs As)
    (hZ : ∀ᶠ s in atTop, JetRel m L R lam Z s) {j : ℕ} (hj : j ≤ m) (i : Fin n) :
    (fun p : Param n => L j p.s p.ξ i / divs p.μ j - ∑ b, R b p.s i * zz Z j b p) =o[𝓛] nn Z m := by
  have e1 : ∀ᶠ p in 𝓛, L j p.s p.ξ i / divs p.μ j - ∑ b, R b p.s i * zz Z j b p =
      ∑ b, ∑ l ∈ range j, (j.choose (l + 1) : ℝ) * (divs p.μ (j - (l + 1)) / divs p.μ j) *
        iteratedDeriv (l + 1) (fun s => R b s i) p.s * zz Z (j - (l + 1)) b p := by
    filter_upwards [tailFilter_s.eventually hZ, H.divs_ge] with p hp hd
    have h0 : ∀ k ≤ m, divs p.μ k ≠ 0 := fun k hk => by have := hd.1 k hk; positivity
    rw [(hp p.ξ).2.2 j (by omega) i, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_range_succ', add_div, Finset.sum_div]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, iteratedDeriv_zero]
    rw [zz, mul_div_assoc, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun l hl => ?_
    have := h0 (j - (l + 1)) (by omega)
    have := h0 j hj
    rw [zz]
    field_simp
  refine IsLittleO.congr' ?_ (EventuallyEq.symm e1) EventuallyEq.rfl
  refine isLittleO_fsum _ fun b _ => isLittleO_fsum _ fun l hl => ?_
  have h1 := H.ratio_isBigO hj (Nat.sub_le j (l + 1)) (j.choose (l + 1) : ℝ)
  have h2 : (fun p : Param n => iteratedDeriv (l + 1) (fun s => R b s i) p.s) =o[𝓛] fun _ => (1:ℝ) :=
    (isLittleO_one_iff ℝ).2 ((H.R_deriv b i l).comp tailFilter_s)
  simpa using (h1.mul_isLittleO h2).mul_isBigO (zz_isBigO Z (by omega) b)

/-- `ξ^{(j+1)}/α_j = R ζ^{(j+1)}/α_j + o(1)` for `j ≤ m`. -/
theorem jet_succ_coord (H : SpectralTail n m L J R lam blk sc Rs As)
    (hZ : ∀ᶠ s in atTop, JetRel m L R lam Z s) {j : ℕ} (hj : j ≤ m) (i : Fin n) :
    (fun p : Param n => L (j + 1) p.s p.ξ i / divs p.μ j - ∑ b, R b p.s i * ww Z j b p)
      =o[𝓛] nn Z m := by
  have e1 : ∀ᶠ p in 𝓛, L (j + 1) p.s p.ξ i / divs p.μ j - ∑ b, R b p.s i * ww Z j b p =
      ∑ b, ∑ l ∈ range (j + 1), ((j + 1).choose (l + 1) : ℝ) * (divs p.μ (j - l) / divs p.μ j) *
        iteratedDeriv (l + 1) (fun s => R b s i) p.s * zz Z (j - l) b p := by
    filter_upwards [tailFilter_s.eventually hZ, H.divs_ge] with p hp hd
    have h0 : ∀ k ≤ m, divs p.μ k ≠ 0 := fun k hk => by have := hd.1 k hk; positivity
    rw [(hp p.ξ).2.2 (j + 1) (by omega) i, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_range_succ', add_div, Finset.sum_div]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, iteratedDeriv_zero]
    rw [ww, mul_div_assoc, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun l hl => ?_
    have := h0 (j - l) (by omega)
    have := h0 j hj
    rw [zz, show j + 1 - (l + 1) = j - l by omega]
    field_simp
  refine IsLittleO.congr' ?_ (EventuallyEq.symm e1) EventuallyEq.rfl
  refine isLittleO_fsum _ fun b _ => isLittleO_fsum _ fun l hl => ?_
  have h1 := H.ratio_isBigO hj (Nat.sub_le j l) ((j + 1).choose (l + 1) : ℝ)
  have h2 : (fun p : Param n => iteratedDeriv (l + 1) (fun s => R b s i) p.s) =o[𝓛] fun _ => (1:ℝ) :=
    (isLittleO_one_iff ℝ).2 ((H.R_deriv b i l).comp tailFilter_s)
  simpa using (h1.mul_isLittleO h2).mul_isBigO (zz_isBigO Z (by omega) b)

theorem U_coord_bounded (a i : Fin n) :
    (fun p : Param n => p.U a i) =O[𝓛] fun _ => (1:ℝ) := by
  have h1 : Tendsto (fun p : Param n => p.U a i) 𝓛 (𝓝 (Rs a i)) :=
    ((EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).continuous.tendsto _).comp (tailFilter_U a)
  exact h1.isBigO_one ℝ

/-- `U_iᵀ R` tends to the projection on block `i`. -/
theorem gram_lim (H : SpectralTail n m L J R lam blk sc Rs As) (a b : Fin n) :
    (fun p : Param n => ⟪p.U a, R b p.s⟫ - if a = b then 1 else 0) =o[𝓛] fun _ => (1:ℝ) := by
  rw [isLittleO_one_iff]
  have h1 : Tendsto (fun p : Param n => ⟪p.U a, R b p.s⟫) 𝓛 (𝓝 ⟪Rs a, Rs b⟫) :=
    (tailFilter_U a).inner ((H.R_lim b).comp tailFilter_s)
  rw [orthonormal_iff_ite.1 H.Rs_orth a b] at h1
  simpa using h1.sub_const (if a = b then (1:ℝ) else 0)

/-- Pairing with `U_a` of a vector that is close to `R c`. -/
theorem pair_with_U (H : SpectralTail n m L J R lam blk sc Rs As) {v : Param n → E n}
    {c : Fin n → Param n → ℝ} {g : Param n → ℝ}
    (h : ∀ i, (fun p => v p i - ∑ b, R b p.s i * c b p) =o[𝓛] g)
    (hc : ∀ b, c b =O[𝓛] g) (a : Fin n) :
    (fun p => ⟪p.U a, v p⟫ - c a p) =o[𝓛] g := by
  have e1 : ∀ p : Param n, ⟪p.U a, v p⟫ - c a p =
      ∑ i, p.U a i * (v p i - ∑ b, R b p.s i * c b p) +
      ∑ b, (⟪p.U a, R b p.s⟫ - if a = b then 1 else 0) * c b p := by
    intro p
    have e2 : ∑ b, (⟪p.U a, R b p.s⟫ - if a = b then 1 else 0) * c b p =
        ∑ i, p.U a i * ∑ b, R b p.s i * c b p - c a p := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      congr 1
      simp only [PiLp.inner_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
      simp; ring
    rw [e2]
    simp only [mul_sub, Finset.sum_sub_distrib, PiLp.inner_apply]
    have : ∑ i, ⟪p.U a i, v p i⟫ = ∑ i, p.U a i * v p i :=
      Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    rw [this]
    ring
  refine IsLittleO.congr' ?_ (Eventually.of_forall fun p => (e1 p).symm) EventuallyEq.rfl
  refine IsLittleO.add (isLittleO_fsum _ fun i _ => ?_) (isLittleO_fsum _ fun b _ => ?_)
  · simpa using (U_coord_bounded a i).mul_isLittleO (h i)
  · simpa using (H.gram_lim a b).mul_isBigO (hc b)

/-- `y_i[ξ] = ζ_{i,i} + o(1)`. -/
theorem y_close (H : SpectralTail n m L J R lam blk sc Rs As)
    (hZ : ∀ᶠ s in atTop, JetRel m L R lam Z s) (a : Fin n) :
    (fun p : Param n => yv blk (fun j => L j p.s) p.μ p.U p.ξ a - zz Z (blk a) a p)
      =o[𝓛] nn Z m := by
  have h1 := H.pair_with_U (v := fun p => (divs p.μ (blk a))⁻¹ • L (blk a) p.s p.ξ)
    (c := fun b => zz Z (blk a) b) (g := nn Z m)
    (fun i => by simpa [div_eq_inv_mul] using H.jet_coord hZ (H.blk_le a) i)
    (fun b => zz_isBigO Z (H.blk_le a) b) a
  refine h1.congr_left fun p => ?_
  simp [yv, inner_smul_right, div_eq_inv_mul]

/-- The vector that is multiplied by `R` at the end of the proof of Lemma 4.1 is bounded. -/
theorem ww_isBigO (H : SpectralTail n m L J R lam blk sc Rs As)
    (hZ : ∀ᶠ s in atTop, JetRel m L R lam Z s) {j : ℕ} (hj : j ≤ m) (b : Fin n) :
    ww Z j b =O[𝓛] fun p => sc j p.s * nn Z m p := by
  rcases le_or_gt (blk b) j with hb | hb
  · refine IsBigO.congr' ?_ (EventuallyEq.symm (H.recursion hZ hj b)) EventuallyEq.rfl
    refine IsBigO.add (isBigO_fsum _ fun l hl => ?_) ?_
    · have h1 := H.ratio_isBigO hj (Nat.sub_le j l) (j.choose l : ℝ)
      have h2 := (H.lam_comp b l).trans (H.sc_comp_O hb hj)
      simpa using (h1.mul h2).mul (zz_isBigO (m := m) Z (by omega) b)
    · exact ((H.errTerm_isLittleO hj b).isBigO).trans (H.nn_isBigO hj)
  · have hjm : j < m := lt_of_lt_of_le hb (H.blk_le b)
    refine IsBigO.congr' ?_ (EventuallyEq.symm (H.ww_eq hjm b)) EventuallyEq.rfl
    exact (H.mu_isBigO hjm).mul (zz_isBigO Z hjm b)

/-- Equation (4.9): `ζ_i^{(i+1)}/(a_i α_i) = A_i^* ζ_{i,i} + o(1)`. -/
theorem ww_diag (H : SpectralTail n m L J R lam blk sc Rs As)
    (hZ : ∀ᶠ s in atTop, JetRel m L R lam Z s) (a : Fin n) :
    (fun p : Param n => ww Z (blk a) a p - sc (blk a) p.s * As a * zz Z (blk a) a p)
      =o[𝓛] fun p => sc (blk a) p.s * nn Z m p := by
  have hbm := H.blk_le a
  have e1 : ∀ᶠ p in 𝓛, ww Z (blk a) a p - sc (blk a) p.s * As a * zz Z (blk a) a p =
      ((∑ l ∈ range (blk a), ((blk a).choose (l + 1) : ℝ) *
        (divs p.μ (blk a - (l + 1)) / divs p.μ (blk a)) *
        iteratedDeriv (l + 1) (lam a) p.s * zz Z (blk a - (l + 1)) a p) +
        (lam a p.s / sc (blk a) p.s - As a) * (sc (blk a) p.s * zz Z (blk a) a p)) +
        errTerm R Z (blk a) a p := by
    filter_upwards [H.recursion hZ hbm a, H.divs_ge, tailFilter_s.eventually (H.sc_ge _ hbm)]
      with p h1 h3 h6
    have h4 : divs p.μ (blk a) ≠ 0 := by linarith [h3.1 _ hbm]
    have h7 : sc (blk a) p.s ≠ 0 := by positivity
    rw [Finset.sum_range_succ'] at h1
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, div_self h4, one_mul,
      iteratedDeriv_zero] at h1
    rw [h1]
    field_simp
    ring
  refine IsLittleO.congr' ?_ (EventuallyEq.symm e1) EventuallyEq.rfl
  refine IsLittleO.add (IsLittleO.add (isLittleO_fsum _ fun l hl => ?_) ?_) ?_
  · have h1 := H.ratio_isBigO hbm (Nat.sub_le (blk a) (l + 1)) ((blk a).choose (l + 1) : ℝ)
    have h2 := H.small hZ a (blk a - (l + 1)) (by simp at hl; omega)
    simpa using (h1.mul (H.lam_comp a (l + 1))).mul_isLittleO h2
  · have h1 : (fun p : Param n => lam a p.s / sc (blk a) p.s - As a) =o[𝓛] fun _ => (1:ℝ) := by
      rw [isLittleO_one_iff]
      simpa using ((H.lam_lim a).comp tailFilter_s).sub_const (As a)
    simpa using h1.mul_isBigO ((isBigO_refl (fun p : Param n => sc (blk a) p.s) _).mul
      (zz_isBigO Z hbm a))
  · exact (H.errTerm_isLittleO hbm a).trans_isBigO (H.nn_isBigO hbm)

/-- `w_i[ξ]/a_i = A_i y_i[ξ] + o(1)`, with `A_i → A_i^*`. -/
theorem w_close (H : SpectralTail n m L J R lam blk sc Rs As)
    (hZ : ∀ᶠ s in atTop, JetRel m L R lam Z s) (a : Fin n) :
    (fun p : Param n => wv blk (fun j => L j p.s) p.μ p.U p.ξ a -
      sc (blk a) p.s * (p.A a * yv blk (fun j => L j p.s) p.μ p.U p.ξ a))
      =o[𝓛] fun p => sc (blk a) p.s * nn Z m p := by
  have hbm := H.blk_le a
  have h1 := H.pair_with_U (v := fun p => (divs p.μ (blk a))⁻¹ • L (blk a + 1) p.s p.ξ)
    (c := fun b => ww Z (blk a) b) (g := fun p => sc (blk a) p.s * nn Z m p)
    (fun i => by
      have := (H.jet_succ_coord hZ hbm i).trans_isBigO (H.nn_isBigO hbm)
      simpa [div_eq_inv_mul] using this)
    (fun b => H.ww_isBigO hZ hbm b) a
  have h2 := H.ww_diag hZ a
  have hA : (fun p : Param n => As a - p.A a) =o[𝓛] fun _ => (1:ℝ) := by
    rw [isLittleO_one_iff]
    simpa using (tendsto_const_nhds (x := As a)).sub (tailFilter_A (m := m) (sc := sc) (Rs := Rs) (As := As) a)
  have hAb : (fun p : Param n => p.A a) =O[𝓛] fun _ => (1:ℝ) := (tailFilter_A a).isBigO_one ℝ
  have hs := isBigO_refl (fun p : Param n => sc (blk a) p.s) 𝓛
  have h3 : (fun p : Param n => (As a - p.A a) * (sc (blk a) p.s * zz Z (blk a) a p))
      =o[𝓛] fun p => sc (blk a) p.s * nn Z m p := by
    simpa using hA.mul_isBigO (hs.mul (zz_isBigO Z hbm a))
  have h4 : (fun p : Param n => sc (blk a) p.s * (p.A a *
      (yv blk (fun j => L j p.s) p.μ p.U p.ξ a - zz Z (blk a) a p)))
      =o[𝓛] fun p => sc (blk a) p.s * nn Z m p := by
    have := hAb.mul_isLittleO (H.y_close hZ a)
    simpa using hs.mul_isLittleO this
  refine ((h1.add h2).add (h3.sub h4)).congr_left fun p => ?_
  simp only [wv, inner_smul_right, div_eq_inv_mul]
  ring

/-- `ξ = U_0 y_0[ξ] + o(1)`. -/
theorem xi_close (H : SpectralTail n m L J R lam blk sc Rs As)
    (hZ : ∀ᶠ s in atTop, JetRel m L R lam Z s) :
    (fun p : Param n => p.ξ - zeroPart blk p.U (yv blk (fun j => L j p.s) p.μ p.U p.ξ))
      =o[𝓛] nn Z m := by
  have e1 : ∀ᶠ p in 𝓛, p.ξ - zeroPart blk p.U (yv blk (fun j => L j p.s) p.μ p.U p.ξ) =
      ∑ a, (if blk a = 0 then
        ((zz Z (blk a) a p - yv blk (fun j => L j p.s) p.μ p.U p.ξ a) • R a p.s +
          yv blk (fun j => L j p.s) p.μ p.U p.ξ a • (R a p.s - p.U a))
        else zz Z 0 a p • R a p.s) := by
    filter_upwards [tailFilter_s.eventually hZ, tailFilter_s.eventually H.orth] with p hp ho
    have h1 : p.ξ = ∑ a, zz Z 0 a p • R a p.s := by
      conv_lhs => rw [frame_expand ho p.ξ]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [zz, (hp p.ξ).1 a]
      simp [divs]
    have h2 : p.ξ - zeroPart blk p.U (yv blk (fun j => L j p.s) p.μ p.U p.ξ) =
        (∑ a, zz Z 0 a p • R a p.s) - zeroPart blk p.U (yv blk (fun j => L j p.s) p.μ p.U p.ξ) := by
      rw [← h1]
    rw [h2, zeroPart, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [h]; module
    · simp
  refine IsLittleO.congr' ?_ (EventuallyEq.symm e1) EventuallyEq.rfl
  have hRb : ∀ a, (fun p : Param n => R a p.s) =O[𝓛] fun _ => (1:ℝ) := fun a =>
    ((H.R_lim a).comp tailFilter_s).isBigO_one ℝ
  have hyb : ∀ a, (fun p : Param n => yv blk (fun j => L j p.s) p.μ p.U p.ξ a) =O[𝓛] nn Z m := by
    intro a
    have := (H.y_close hZ a).isBigO.add (zz_isBigO (m := m) Z (H.blk_le a) a)
    simpa using this
  have hterm : ∀ a, (fun p : Param n => if blk a = 0 then
        ((zz Z (blk a) a p - yv blk (fun j => L j p.s) p.μ p.U p.ξ a) • R a p.s +
          yv blk (fun j => L j p.s) p.μ p.U p.ξ a • (R a p.s - p.U a))
        else zz Z 0 a p • R a p.s) =o[𝓛] nn Z m := by
    intro a
    by_cases h : blk a = 0
    · simp only [h, ite_true]
      have h1 : (fun p : Param n => (zz Z 0 a p - yv blk (fun j => L j p.s) p.μ p.U p.ξ a) • R a p.s)
          =o[𝓛] nn Z m := by
        have h2 := (H.y_close hZ a).neg_left
        rw [h] at h2
        have h3 : (fun p : Param n => zz Z 0 a p - yv blk (fun j => L j p.s) p.μ p.U p.ξ a)
            =o[𝓛] nn Z m := h2.congr_left fun p => by ring
        simpa using h3.smul_isBigO (hRb a)
      have h4 : (fun p : Param n => yv blk (fun j => L j p.s) p.μ p.U p.ξ a • (R a p.s - p.U a))
          =o[𝓛] nn Z m := by
        have h5 : (fun p : Param n => R a p.s - p.U a) =o[𝓛] fun _ => (1:ℝ) := by
          rw [isLittleO_one_iff]
          simpa using ((H.R_lim a).comp tailFilter_s).sub
            (tailFilter_U (m := m) (sc := sc) (Rs := Rs) (As := As) a)
        simpa using (hyb a).smul_isLittleO h5
      exact h1.add h4
    · simp only [h, ite_false]
      simpa using (H.small hZ a 0 (Nat.pos_of_ne_zero h)).smul_isBigO (hRb a)
  have := IsLittleO.sum (s := univ) fun a _ => hterm a
  refine this.congr_left fun p => ?_
  simp

/-- The diagonal entries, and hence everything, are dominated by `|y[ξ]|`. -/
theorem nn_isBigO_y (H : SpectralTail n m L J R lam blk sc Rs As)
    (hZ : ∀ᶠ s in atTop, JetRel m L R lam Z s) :
    nn Z m =O[𝓛] fun p => ‖yv blk (fun j => L j p.s) p.μ p.U p.ξ‖ := by
  obtain ⟨K, hK, hb⟩ := (H.nn_isBigO_dd hZ).exists_pos
  -- `dd ≤ n ‖y‖ + o(N)`
  have h1 : ∀ᶠ p in 𝓛, ∀ a, |yv blk (fun j => L j p.s) p.μ p.U p.ξ a - zz Z (blk a) a p| ≤
      (1 / (2 * K * (n + 1))) * nn Z m p := by
    refine eventually_all.2 fun a => ?_
    filter_upwards [(H.y_close hZ a).def (show (0:ℝ) < 1 / (2 * K * (n + 1)) by positivity)] with p hp
    simpa [abs_of_nonneg (nn_nonneg Z p)] using hp
  refine IsBigO.of_bound (2 * K * (n + 1)) ?_
  filter_upwards [h1, hb.bound] with p h1 h2
  have hN := nn_nonneg (m := m) Z p
  rw [Real.norm_of_nonneg hN, Real.norm_of_nonneg (dd_nonneg Z blk p)] at h2
  have h3 : dd Z blk p ≤ (n + 1) * ‖yv blk (fun j => L j p.s) p.μ p.U p.ξ‖ + (1 / (2 * K)) * nn Z m p := by
    have h4 : ∀ a, |zz Z (blk a) a p| ≤ ‖yv blk (fun j => L j p.s) p.μ p.U p.ξ‖ +
        (1 / (2 * K * (n + 1))) * nn Z m p := by
      intro a
      have h5 := h1 a
      have h6 : |yv blk (fun j => L j p.s) p.μ p.U p.ξ a| ≤ ‖yv blk (fun j => L j p.s) p.μ p.U p.ξ‖ :=
        (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ a)
      have h7 := abs_sub_abs_le_abs_sub (zz Z (blk a) a p) (yv blk (fun j => L j p.s) p.μ p.U p.ξ a)
      rw [abs_sub_comm] at h7
      linarith
    calc dd Z blk p ≤ ∑ _a : Fin n, (‖yv blk (fun j => L j p.s) p.μ p.U p.ξ‖ +
        (1 / (2 * K * (n + 1))) * nn Z m p) := Finset.sum_le_sum fun a _ => h4 a
      _ = n * ‖yv blk (fun j => L j p.s) p.μ p.U p.ξ‖ + n * ((1 / (2 * K * (n + 1))) * nn Z m p) := by
        simp [mul_add]
      _ ≤ _ := by
        have h8 : (n:ℝ) * ((1 / (2 * K * (n + 1))) * nn Z m p) ≤ (1 / (2 * K)) * nn Z m p := by
          have : (n:ℝ) * (1 / (2 * K * (n + 1))) ≤ 1 / (2 * K) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          calc (n:ℝ) * ((1 / (2 * K * (n + 1))) * nn Z m p) =
              ((n:ℝ) * (1 / (2 * K * (n + 1)))) * nn Z m p := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right this hN
        nlinarith [norm_nonneg (yv blk (fun j => L j p.s) p.μ p.U p.ξ)]
  rw [Real.norm_of_nonneg hN, norm_norm]
  have h9 : K * ((1 / (2 * K)) * nn Z m p) = nn Z m p / 2 := by field_simp
  have h10 := mul_le_mul_of_nonneg_left h3 hK.le
  nlinarith

/-- **Lemma 4.1** with the remark after its proof. For every `η > 0` there are a neighborhood
of the limit frame `R_*` and of the limits `A^*` and a time after which (4.6) holds for all
frames `U` and diagonal entries `A` in these neighborhoods, for all admissible `μ` and all `ξ`. -/
theorem differential_estimate (H : SpectralTail n m L J R lam blk sc Rs As) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ s in atTop, ∀ (U : Fin n → E n) (A : Fin n → ℝ), (∀ a, ‖U a - Rs a‖ < δ) →
      (∀ a, |A a - As a| < δ) → ∀ μ, Admissible m (fun i => sc i s) μ → ∀ ξ,
        DiffEst η m blk (fun i => sc i s) A U ξ
          (yv blk (fun j => L j s) μ U ξ) (wv blk (fun j => L j s) μ U ξ) := by
  obtain ⟨Z, hZ⟩ := H.jet_relations (m + 1)
  have hZ' : ∀ᶠ s in atTop, JetRel m L R lam Z s := hZ
  have hy := H.nn_isBigO_y hZ'
  have h1 := ((H.xi_close hZ').trans_isBigO hy).def hη
  have h2 : ∀ᶠ p in tailFilter m sc Rs As, ∀ a,
      |wv blk (fun j => L j p.s) p.μ p.U p.ξ a -
        sc (blk a) p.s * (p.A a * yv blk (fun j => L j p.s) p.μ p.U p.ξ a)| ≤
      η / (n + 1) * (sc (blk a) p.s * ‖yv blk (fun j => L j p.s) p.μ p.U p.ξ‖) := by
    refine eventually_all.2 fun a => ?_
    have h3 := (H.w_close hZ' a).trans_isBigO
      ((isBigO_refl (fun p : Param n => sc (blk a) p.s) _).mul hy)
    filter_upwards [h3.def (show 0 < η / (n + 1) by positivity),
      tailFilter_s.eventually (H.sc_ge _ (H.blk_le a))] with p h4 h5
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h4
  have hsc : ∀ᶠ p in tailFilter m sc Rs As, ∀ i ∈ range (m + 1), 1 ≤ sc i p.s :=
    tailFilter_s.eventually ((Finset.eventually_all _).2 fun i hi => H.sc_ge i (by simp at hi; omega))
  refine tailFilter_extract (P := fun p => DiffEst η m blk (fun i => sc i p.s) p.A p.U p.ξ
    (yv blk (fun j => L j p.s) p.μ p.U p.ξ) (wv blk (fun j => L j p.s) p.μ p.U p.ξ)) ?_
  filter_upwards [h1, h2, hsc] with p h1 h2 hsc
  refine ⟨by simpa using h1, fun i hi => ?_⟩
  have hsi : 1 ≤ sc i p.s := hsc i (by simp; omega)
  refine (norm_le_sum_abs _).trans ?_
  calc ∑ a, |blockPart blk i (wv blk (fun j => L j p.s) p.μ p.U p.ξ -
        sc i p.s • diagMul p.A (yv blk (fun j => L j p.s) p.μ p.U p.ξ)) a|
      ≤ ∑ _a : Fin n, η / (n + 1) * (sc i p.s * ‖yv blk (fun j => L j p.s) p.μ p.U p.ξ‖) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [blockPart_apply]
        split_ifs with h
        · have := h2 a
          rw [h] at this
          simpa [diagMul] using this
        · rw [abs_zero]; positivity
    _ = n * (η / (n + 1)) * (sc i p.s * ‖yv blk (fun j => L j p.s) p.μ p.U p.ξ‖) := by
        simp; ring
    _ ≤ η * sc i p.s * ‖yv blk (fun j => L j p.s) p.μ p.U p.ξ‖ := by
        have h3 : (n:ℝ) * (η / (n + 1)) ≤ η := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        rw [mul_assoc η]
        exact mul_le_mul_of_nonneg_right h3 (by positivity)

end SpectralTail

/-- "In particular the linear map `ξ ↦ y[ξ]` is invertible": it is injective. -/
theorem DiffEst.eq_zero {n m : ℕ} {η : ℝ} {blk : Fin n → ℕ} {a : ℕ → ℝ} {A : Fin n → ℝ}
    {U : Fin n → E n} {ξ w : E n} (h : DiffEst η m blk a A U ξ 0 w) : ξ = 0 := by
  have h1 := h.space
  have h2 : zeroPart blk U 0 = 0 := by simp [zeroPart]
  rw [h2] at h1
  simpa using h1

end LinearFlow
