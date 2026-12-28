module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import LinearFlow.Spectral.Weyl

/-!
# Exact relations between the jets of a linearized solution at one time

Lemma 4.1 uses the solution `ξ(s)` of `ξ' = J ξ` with a prescribed value at one time.
Here we prove the identities that Leibniz's rule gives at that time, for the vector
`ζ = Rᵀ ξ` in a moving orthonormal eigenframe `R`.
-/

@[expose] public section


open Set Filter Topology Finset
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- A sequence of functions, each the derivative of the previous one. -/
theorem tower_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ℕ → ℝ → V}
    {I : Set ℝ} (hI : IsOpen I) {N : ℕ}
    (h : ∀ j ≤ N, ∀ s ∈ I, HasDerivAt (g j) (g (j + 1) s) s) :
    (∀ j ≤ N, ∀ s ∈ I, iteratedDeriv j (g 0) s = g j s) ∧ ContDiffOn ℝ N (g 0) I := by
  have h1 : ∀ j ≤ N, ∀ s ∈ I, iteratedDeriv j (g 0) s = g j s := by
    intro j
    induction j with
    | zero => intro _ s _; simp
    | succ j ih =>
      intro hj s hs
      rw [iteratedDeriv_succ]
      have : iteratedDeriv j (g 0) =ᶠ[𝓝 s] g j := by
        filter_upwards [hI.mem_nhds hs] with r hr using ih (by omega) r hr
      rw [this.deriv_eq]
      exact (h j (by omega) s hs).deriv
  refine ⟨h1, ?_⟩
  apply contDiffOn_of_differentiableOn_deriv
  intro j hj
  have hj' : j ≤ N := by exact_mod_cast hj
  have h2 : EqOn (iteratedDerivWithin j (g 0) I) (g j) I := fun s hs => by
    rw [iteratedDerivWithin_of_isOpen hI hs, h1 j hj' s hs]
  exact DifferentiableOn.congr
    (fun s hs => (h j hj' s hs).differentiableAt.differentiableWithinAt) h2

/-- The rotation speed of the eigenframe, `Ω = -Rᵀ R'`. -/
def frameSpeed {n : ℕ} (R : Fin n → ℝ → E n) (a b : Fin n) (s : ℝ) : ℝ := ⟪deriv (R a) s, R b s⟫

/-- The operator in its eigenframe. -/
theorem apply_expand {n : ℕ} {T : (E n) →L[ℝ] (E n)} {r : Fin n → E n} {c : Fin n → ℝ}
    (hr : Orthonormal ℝ r) (h : ∀ a, T (r a) = c a • r a) (w : E n) :
    T w = ∑ a, (c a * ⟪r a, w⟫) • r a := by
  conv_lhs => rw [frame_expand hr w, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, h, smul_smul, mul_comm]

/-- Local solution of the linearized equation with a prescribed value at time `s₀`. -/
theorem exists_local_solution {n : ℕ} {J : ℝ → (E n) →L[ℝ] (E n)} {R : Fin n → ℝ → E n}
    {lam : Fin n → ℝ → ℝ} {s₁ : ℝ} (horth : ∀ s > s₁, Orthonormal ℝ fun a => R a s)
    (heig : ∀ s > s₁, ∀ a, J s (R a s) = lam a s • R a s)
    (hR : ∀ a, ContDiffOn ℝ 1 (R a) (Ioi s₁)) (hlam : ∀ a, ContDiffOn ℝ 1 (lam a) (Ioi s₁))
    {s₀ : ℝ} (hs₀ : s₁ < s₀) (v : E n) :
    ∃ I : Set ℝ, IsOpen I ∧ s₀ ∈ I ∧ I ⊆ Ioi s₁ ∧ ∃ ξ : ℝ → E n, ξ s₀ = v ∧
      ∀ t ∈ I, HasDerivAt ξ (J t (ξ t)) t := by
  let f : (E n) × ℝ → (E n) × ℝ := fun p => (∑ a, (lam a p.2 * ⟪R a p.2, p.1⟫) • R a p.2, 1)
  have hf : ContDiffAt ℝ 1 f (v, s₀) := by
    have hRa : ∀ a, ContDiffAt ℝ 1 (fun p : (E n) × ℝ => R a p.2) (v, s₀) := fun a =>
      ContDiffAt.comp (v, s₀) (g := R a) ((hR a).contDiffAt (Ioi_mem_nhds hs₀)) contDiffAt_snd
    have hla : ∀ a, ContDiffAt ℝ 1 (fun p : (E n) × ℝ => lam a p.2) (v, s₀) := fun a =>
      ContDiffAt.comp (v, s₀) (g := lam a) ((hlam a).contDiffAt (Ioi_mem_nhds hs₀)) contDiffAt_snd
    refine ContDiffAt.prodMk (ContDiffAt.sum fun a _ => ?_) contDiffAt_const
    exact ((hla a).mul ((hRa a).inner ℝ contDiffAt_fst)).smul (hRa a)
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ s₀
  have hmem : s₀ ∈ Ioo (s₀ - ε) (s₀ + ε) := ⟨by linarith, by linarith⟩
  -- the clock component is the time
  have hclock : ∀ t ∈ Ioo (s₀ - ε) (s₀ + ε), (α t).2 = t := by
    intro t ht
    have hd : ∀ r ∈ Ioo (s₀ - ε) (s₀ + ε), HasDerivAt (fun r => (α r).2 - r) 0 r := fun r hr => by
      have h1 : HasDerivAt (fun r => (α r).2) (1:ℝ) r :=
        (hasFDerivAt_snd (𝕜 := ℝ) (p := α r)).comp_hasDerivAt r (hα r hr)
      exact (h1.fun_sub (hasDerivAt_id' r)).congr_deriv (by simp)
    have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hd r hr).deriv) ht hmem
    simp only [hα0, sub_self] at this
    linarith
  refine ⟨Ioo (s₀ - ε) (s₀ + ε) ∩ Ioi s₁, isOpen_Ioo.inter isOpen_Ioi, ⟨hmem, hs₀⟩,
    inter_subset_right, fun t => (α t).1, by simp [hα0], ?_⟩
  rintro t ⟨ht, ht1⟩
  have h1 : HasDerivAt (fun r => (α r).1) (f (α t)).1 t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t (hα t ht)
  refine h1.congr_deriv ?_
  show ∑ a, (lam a (α t).2 * ⟪R a (α t).2, (α t).1⟫) • R a (α t).2 = _
  rw [hclock t ht]
  exact (apply_expand (horth t ht1) (heig t ht1) _).symm

/-- **Jet relations.** The derivatives `Z j a = ζ_a^{(j)}(s₀)` of the coordinates of a
linearized solution in the eigenframe satisfy Leibniz's rule for `ζ' = (Λ + Ω) ζ`,
and `D_x f_j ξ = ξ^{(j)}` is recovered by Leibniz's rule for `ξ = R ζ`. -/
theorem exists_jet_relations {n N : ℕ} {L : ℕ → ℝ → (E n) →L[ℝ] (E n)}
    {J : ℝ → (E n) →L[ℝ] (E n)} {R : Fin n → ℝ → E n} {lam : Fin n → ℝ → ℝ} {s₁ : ℝ}
    (hL0 : ∀ s, L 0 s = ContinuousLinearMap.id ℝ _)
    (hL : ∀ j ≤ N, ∀ s > s₁, HasDerivAt (L j) (L (j + 1) s - (L j s).comp (J s)) s)
    (horth : ∀ s > s₁, Orthonormal ℝ fun a => R a s)
    (heig : ∀ s > s₁, ∀ a, J s (R a s) = lam a s • R a s)
    (hR : ∀ a, ContDiffOn ℝ (N + 1 : ℕ) (R a) (Ioi s₁))
    (hlam : ∀ a, ContDiffOn ℝ (N + 1 : ℕ) (lam a) (Ioi s₁))
    {s₀ : ℝ} (hs₀ : s₁ < s₀) (v : E n) :
    ∃ Z : ℕ → Fin n → ℝ, (∀ a, Z 0 a = ⟪R a s₀, v⟫) ∧
      (∀ j < N, ∀ a, Z (j + 1) a =
        ∑ l ∈ range (j + 1), (j.choose l : ℝ) * iteratedDeriv l (lam a) s₀ * Z (j - l) a +
        ∑ b, ∑ l ∈ range (j + 1),
          (j.choose l : ℝ) * iteratedDeriv l (frameSpeed R a b) s₀ * Z (j - l) b) ∧
      (∀ j ≤ N, ∀ i, L j s₀ v i = ∑ a, ∑ l ∈ range (j + 1),
          (j.choose l : ℝ) * iteratedDeriv l (fun s => R a s i) s₀ * Z (j - l) a) := by
  have hN1 : ((1 : ℕ) : WithTop ℕ∞) ≤ ((N + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_left 1 N
  obtain ⟨I, hI, hs₀I, hIs, ξ, hξ0, hξ⟩ := exists_local_solution horth heig
    (fun a => (hR a).of_le (by exact_mod_cast hN1)) (fun a => (hlam a).of_le (by exact_mod_cast hN1)) hs₀ v
  -- the derivatives of `ξ`
  have htower : ∀ j ≤ N, ∀ s ∈ I, HasDerivAt (fun t => L j t (ξ t)) (L (j + 1) s (ξ s)) s := by
    intro j hj s hs
    have h1 := (hL j hj s (hIs hs)).clm_apply (hξ s hs)
    refine h1.congr_deriv ?_
    show L (j + 1) s (ξ s) - L j s (J s (ξ s)) + L j s (J s (ξ s)) = _
    abel
  obtain ⟨hder, hsm⟩ := tower_smooth hI htower
  have hξeq : (fun t => L 0 t (ξ t)) = ξ := by funext t; simp [hL0]
  rw [hξeq] at hsm hder
  have hInhds : I ∈ 𝓝 s₀ := hI.mem_nhds hs₀I
  have hξat : ContDiffAt ℝ N ξ s₀ := hsm.contDiffAt hInhds
  have hNle : ((N : ℕ) : WithTop ℕ∞) ≤ ((N + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ N
  have hRat : ∀ a, ContDiffAt ℝ N (R a) s₀ := fun a =>
    ((hR a).of_le hNle).contDiffAt (Ioi_mem_nhds hs₀)
  have hlat : ∀ a, ContDiffAt ℝ N (lam a) s₀ := fun a =>
    ((hlam a).of_le hNle).contDiffAt (Ioi_mem_nhds hs₀)
  have hR'at : ∀ a, ContDiffAt ℝ N (deriv (R a)) s₀ := fun a =>
    ((hR a).deriv_of_isOpen isOpen_Ioi (by norm_cast)).contDiffAt (Ioi_mem_nhds hs₀)
  have hOat : ∀ a b, ContDiffAt ℝ N (frameSpeed R a b) s₀ := fun a b => (hR'at a).inner ℝ (hRat b)
  let ζ : Fin n → ℝ → ℝ := fun a t => ⟪R a t, ξ t⟫
  have hζat : ∀ a, ContDiffAt ℝ N (ζ a) s₀ := fun a => (hRat a).inner ℝ hξat
  -- the differential equation of `ζ`
  have hζ' : ∀ a, deriv (ζ a) =ᶠ[𝓝 s₀]
      fun t => lam a t * ζ a t + ∑ b, frameSpeed R a b t * ζ b t := by
    intro a
    filter_upwards [hInhds] with t ht
    have hRd : HasDerivAt (R a) (deriv (R a) t) t :=
      (((hR a).differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds (hIs ht))).hasDerivAt
    have h1 := (hRd.inner ℝ (hξ t ht)).deriv
    have h2 : ⟪R a t, J t (ξ t)⟫ = lam a t * ζ a t := by
      rw [apply_expand (horth t (hIs ht)) (heig t (hIs ht)), inner_sum, Finset.sum_eq_single a]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, (horth t (hIs ht)).1 a]; simp [ζ]
      · intro b _ hb
        rw [inner_smul_right, (horth t (hIs ht)).2 (Ne.symm hb), mul_zero]
      · simp
    have h3 : ⟪deriv (R a) t, ξ t⟫ = ∑ b, frameSpeed R a b t * ζ b t := by
      conv_lhs => rw [frame_expand (horth t (hIs ht)) (ξ t), inner_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [inner_smul_right, mul_comm]; rfl
    rw [show deriv (ζ a) t = _ from h1, h2, h3]
  refine ⟨fun j a => iteratedDeriv j (ζ a) s₀, fun a => by simp [ζ, hξ0], ?_, ?_⟩
  · intro j hj a
    have hjN : ((j : ℕ) : WithTop ℕ∞) ≤ ((N : ℕ) : WithTop ℕ∞) := by exact_mod_cast hj.le
    show iteratedDeriv (j + 1) (ζ a) s₀ = _
    rw [iteratedDeriv_succ', (hζ' a).iteratedDeriv_eq]
    have h1 : ContDiffAt ℝ j (fun t => lam a t * ζ a t) s₀ :=
      ((hlat a).of_le hjN).mul ((hζat a).of_le hjN)
    have h2 : ∀ b, ContDiffAt ℝ j (fun t => frameSpeed R a b t * ζ b t) s₀ := fun b =>
      ((hOat a b).of_le hjN).mul ((hζat b).of_le hjN)
    rw [iteratedDeriv_fun_add h1 (ContDiffAt.sum fun b _ => h2 b),
      iteratedDeriv_fun_sum fun b _ => h2 b,
      iteratedDeriv_fun_mul ((hlat a).of_le hjN) ((hζat a).of_le hjN)]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [iteratedDeriv_fun_mul ((hOat a b).of_le hjN) ((hζat b).of_le hjN)]
  · intro j hj i
    have hjN : ((j : ℕ) : WithTop ℕ∞) ≤ ((N : ℕ) : WithTop ℕ∞) := by exact_mod_cast hj
    have hRi : ∀ a, ContDiffAt ℝ j (fun t => R a t i) s₀ := fun a =>
      (contDiffAt_euclidean.1 ((hRat a).of_le hjN)) i
    -- the `i`-th coordinate of the `j`-th derivative of `ξ`
    have h1 : iteratedDeriv j (fun t => ξ t i) s₀ = L j s₀ v i := by
      have h2 : ∀ j ≤ N, ∀ s ∈ I, HasDerivAt (fun t => L j t (ξ t) i) (L (j + 1) s (ξ s) i) s :=
        fun j hj s hs => (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
          (htower j hj s hs)
      have h3 := (tower_smooth (g := fun j t => L j t (ξ t) i) hI h2).1 j hj s₀ hs₀I
      simpa [hL0, hξ0] using h3
    rw [← h1]
    have h2 : (fun t => ξ t i) =ᶠ[𝓝 s₀] fun t => ∑ a, R a t i * ζ a t := by
      filter_upwards [hInhds] with t ht
      have := congrArg (fun w : E n => w i) (frame_expand (horth t (hIs ht)) (ξ t))
      simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply] at this
      rw [this]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact mul_comm _ _
    rw [h2.iteratedDeriv_eq, iteratedDeriv_fun_sum fun a _ => (hRi a).mul ((hζat a).of_le hjN)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [iteratedDeriv_fun_mul (hRi a) ((hζat a).of_le hjN)]

end LinearFlow
