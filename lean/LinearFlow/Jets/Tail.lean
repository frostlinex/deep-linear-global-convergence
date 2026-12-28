module

public import LinearFlow.Jets.Local
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Section 4.1: spectral data along a trajectory, and vanishing of the frame speed

`SpectralTail` lists the asymptotic properties (4.1)-(4.3) of the eigenframe `R`, the
eigenvalues `lam`, the scales `sc` and the limits `Rs = R_*`, `As = A^*`.
Block numbers are attached to column indices by `blk`.
-/

@[expose] public section


open Set Filter Topology Finset Asymptotics
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The data of Section 4.1 along one trajectory, equations (4.1)-(4.3). `L j s` is
`D_x f_j` and `J s` is the Jacobian along the trajectory. -/
structure SpectralTail (n m : ℕ) (L : ℕ → ℝ → (E n) →L[ℝ] (E n)) (J : ℝ → (E n) →L[ℝ] (E n))
    (R : Fin n → ℝ → E n) (lam : Fin n → ℝ → ℝ) (blk : Fin n → ℕ) (sc : ℕ → ℝ → ℝ)
    (Rs : Fin n → E n) (As : Fin n → ℝ) : Prop where
  L_zero : ∀ s, L 0 s = ContinuousLinearMap.id ℝ _
  L_succ : ∀ j, ∀ᶠ s in atTop, HasDerivAt (L j) (L (j + 1) s - (L j s).comp (J s)) s
  orth : ∀ᶠ s in atTop, Orthonormal ℝ fun a => R a s
  eig : ∀ᶠ s in atTop, ∀ a, J s (R a s) = lam a s • R a s
  R_smooth : ∀ (N : ℕ) a, ∀ᶠ s in atTop, ContDiffAt ℝ N (R a) s
  lam_smooth : ∀ (N : ℕ) a, ∀ᶠ s in atTop, ContDiffAt ℝ N (lam a) s
  R_lim : ∀ a, Tendsto (R a) atTop (𝓝 (Rs a))
  R_deriv : ∀ a i j, Tendsto (iteratedDeriv (j + 1) fun s => R a s i) atTop (𝓝 0)
  blk_le : ∀ a, blk a ≤ m
  sc_zero : ∀ s, sc 0 s = 1
  sc_ge : ∀ i ≤ m, ∀ᶠ s in atTop, 1 ≤ sc i s
  sc_gap : ∀ i < m, sc i =o[atTop] sc (i + 1)
  lam_bigO : ∀ a j, iteratedDeriv j (lam a) =O[atTop] sc (blk a)
  lam_lim : ∀ a, Tendsto (fun s => lam a s / sc (blk a) s) atTop (𝓝 (As a))
  As_ne : ∀ a, blk a ≠ 0 → As a ≠ 0

variable {n m : ℕ} {L : ℕ → ℝ → (E n) →L[ℝ] (E n)} {J : ℝ → (E n) →L[ℝ] (E n)}
    {R : Fin n → ℝ → E n} {lam : Fin n → ℝ → ℝ} {blk : Fin n → ℕ} {sc : ℕ → ℝ → ℝ}
    {Rs : Fin n → E n} {As : Fin n → ℝ}

namespace SpectralTail

theorem sc_isBigO (H : SpectralTail n m L J R lam blk sc Rs As) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ m) : sc i =O[atTop] sc j := by
  induction j, hij using Nat.le_induction with
  | base => exact isBigO_refl _ _
  | succ k _ ih => exact (ih (by omega)).trans (H.sc_gap k (by omega)).isBigO

theorem sc_isLittleO (H : SpectralTail n m L J R lam blk sc Rs As) {i j : ℕ} (hij : i < j)
    (hj : j ≤ m) : sc i =o[atTop] sc j :=
  (H.sc_gap i (by omega)).trans_isBigO (H.sc_isBigO (Nat.succ_le_of_lt hij) hj)

theorem Rs_orth (H : SpectralTail n m L J R lam blk sc Rs As) : Orthonormal ℝ Rs := by
  rw [orthonormal_iff_ite]
  intro a b
  have h1 : Tendsto (fun s => ⟪R a s, R b s⟫) atTop (𝓝 ⟪Rs a, Rs b⟫) := (H.R_lim a).inner (H.R_lim b)
  refine tendsto_nhds_unique h1 ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [H.orth] with s hs
  exact (orthonormal_iff_ite.1 hs a b).symm

theorem R_coord_smooth (H : SpectralTail n m L J R lam blk sc Rs As) (N : ℕ) (a i : Fin n) :
    ∀ᶠ s in atTop, ContDiffAt ℝ N (fun s => R a s i) s := by
  filter_upwards [H.R_smooth N a] with s hs using contDiffAt_euclidean.1 hs i

/-- Each derivative of the frame converges. -/
theorem R_deriv_lim (H : SpectralTail n m L J R lam blk sc Rs As) (a i : Fin n) (j : ℕ) :
    ∃ c : ℝ, Tendsto (iteratedDeriv j fun s => R a s i) atTop (𝓝 c) := by
  cases j with
  | zero =>
    refine ⟨Rs a i, ?_⟩
    simp only [iteratedDeriv_zero]
    exact ((EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).continuous.tendsto _).comp (H.R_lim a)
  | succ j => exact ⟨0, H.R_deriv a i j⟩

/-- All derivatives of `Ω = -RᵀR'` tend to `0`. -/
theorem frameSpeed_lim (H : SpectralTail n m L J R lam blk sc Rs As) (a b : Fin n) (l : ℕ) :
    Tendsto (iteratedDeriv l (frameSpeed R a b)) atTop (𝓝 0) := by
  -- expand in coordinates
  have h1 : ∀ᶠ s in atTop, iteratedDeriv l (frameSpeed R a b) s =
      ∑ i, ∑ k ∈ range (l + 1), (l.choose k : ℝ) *
        iteratedDeriv (k + 1) (fun s => R a s i) s * iteratedDeriv (l - k) (fun s => R b s i) s := by
    have hsm : ∀ᶠ s in atTop, (∀ i, ContDiffAt ℝ (l + 1 : ℕ) (fun s => R a s i) s) ∧
        (∀ i, ContDiffAt ℝ l (fun s => R b s i) s) ∧ DifferentiableAt ℝ (R a) s := by
      refine (eventually_all.2 fun i => H.R_coord_smooth _ a i).and
        ((eventually_all.2 fun i => H.R_coord_smooth _ b i).and ?_)
      filter_upwards [H.R_smooth 1 a] with s hs using hs.differentiableAt (by simp)
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hsm
    filter_upwards [eventually_gt_atTop s₀] with s hs
    have h2 : frameSpeed R a b =ᶠ[𝓝 s] fun t => ∑ i, deriv (fun s => R a s i) t * R b t i := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      have hd : ∀ i, deriv (fun s => R a s i) t = deriv (R a) t i := fun i =>
        ((EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
          (hs₀ t (le_of_lt ht)).2.2.hasDerivAt).deriv
      simp only [frameSpeed, PiLp.inner_apply, hd]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    have hda : ∀ i, ContDiffAt ℝ l (deriv fun s => R a s i) s := fun i => by
      have hon : ContDiffOn ℝ (l + 1 : ℕ) (fun s => R a s i) (Ioi s₀) := fun t ht =>
        ((hs₀ t (le_of_lt ht)).1 i).contDiffWithinAt
      exact (hon.deriv_of_isOpen isOpen_Ioi (by norm_cast)).contDiffAt (Ioi_mem_nhds hs)
    have hdb : ∀ i, ContDiffAt ℝ l (fun s => R b s i) s := (hs₀ s hs.le).2.1
    rw [h2.iteratedDeriv_eq, iteratedDeriv_fun_sum fun i _ => (hda i).mul (hdb i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDeriv_fun_mul (hda i) (hdb i)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← iteratedDeriv_succ']
  refine Tendsto.congr' (EventuallyEq.symm h1) ?_
  have h2 : ∀ i, ∀ k ∈ range (l + 1), Tendsto (fun s => (l.choose k : ℝ) *
        iteratedDeriv (k + 1) (fun s => R a s i) s * iteratedDeriv (l - k) (fun s => R b s i) s)
        atTop (𝓝 0) := by
    intro i k _
    obtain ⟨c, hc⟩ := H.R_deriv_lim b i (l - k)
    simpa using ((H.R_deriv a i k).const_mul (l.choose k : ℝ)).mul hc
  simpa using tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ (h2 i)

/-- The jet relations hold for all large `s` and all vectors. -/
theorem jet_relations (H : SpectralTail n m L J R lam blk sc Rs As) (N : ℕ) :
    ∃ Z : ℝ → (E n) → ℕ → Fin n → ℝ, ∀ᶠ s in atTop, ∀ v, (∀ a, Z s v 0 a = ⟪R a s, v⟫) ∧
      (∀ j < N, ∀ a, Z s v (j + 1) a =
        ∑ l ∈ range (j + 1), (j.choose l : ℝ) * iteratedDeriv l (lam a) s * Z s v (j - l) a +
        ∑ b, ∑ l ∈ range (j + 1),
          (j.choose l : ℝ) * iteratedDeriv l (frameSpeed R a b) s * Z s v (j - l) b) ∧
      (∀ j ≤ N, ∀ i, L j s v i = ∑ a, ∑ l ∈ range (j + 1),
          (j.choose l : ℝ) * iteratedDeriv l (fun s => R a s i) s * Z s v (j - l) a) := by
  classical
  have h1 : ∀ᶠ s in atTop, (∀ j ∈ range (N + 1), HasDerivAt (L j) (L (j + 1) s - (L j s).comp (J s)) s) ∧
      Orthonormal ℝ (fun a => R a s) ∧ (∀ a, J s (R a s) = lam a s • R a s) ∧
      (∀ a, ContDiffAt ℝ (N + 1 : ℕ) (R a) s) ∧ (∀ a, ContDiffAt ℝ (N + 1 : ℕ) (lam a) s) :=
    ((Finset.eventually_all _).2 fun j _ => H.L_succ j).and (H.orth.and (H.eig.and
      ((eventually_all.2 fun a => H.R_smooth _ a).and (eventually_all.2 fun a => H.lam_smooth _ a))))
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 h1
  have key : ∀ s v, ∃ Z : ℕ → Fin n → ℝ, s₁ < s → (∀ a, Z 0 a = ⟪R a s, v⟫) ∧
      (∀ j < N, ∀ a, Z (j + 1) a =
        ∑ l ∈ range (j + 1), (j.choose l : ℝ) * iteratedDeriv l (lam a) s * Z (j - l) a +
        ∑ b, ∑ l ∈ range (j + 1),
          (j.choose l : ℝ) * iteratedDeriv l (frameSpeed R a b) s * Z (j - l) b) ∧
      (∀ j ≤ N, ∀ i, L j s v i = ∑ a, ∑ l ∈ range (j + 1),
          (j.choose l : ℝ) * iteratedDeriv l (fun s => R a s i) s * Z (j - l) a) := by
    intro s v
    by_cases hs : s₁ < s
    · obtain ⟨Z, hZ⟩ := exists_jet_relations (N := N) H.L_zero
        (fun j hj t ht => (hs₁ t (le_of_lt ht)).1 j (by simpa [Finset.mem_range] using Nat.lt_succ_of_le hj))
        (fun t ht => (hs₁ t (le_of_lt ht)).2.1) (fun t ht => (hs₁ t (le_of_lt ht)).2.2.1)
        (fun a t ht => ((hs₁ t (le_of_lt ht)).2.2.2.1 a).contDiffWithinAt)
        (fun a t ht => ((hs₁ t (le_of_lt ht)).2.2.2.2 a).contDiffWithinAt) hs v
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose Z hZ using key
  exact ⟨Z, by filter_upwards [eventually_gt_atTop s₁] with s hs v using hZ s v hs⟩

end SpectralTail
end LinearFlow
