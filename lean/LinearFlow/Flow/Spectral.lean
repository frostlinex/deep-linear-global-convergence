module

public import LinearFlow.Flow.Jets
public import LinearFlow.Flow.Blocks
public import LinearFlow.Spectral.Frame
public import LinearFlow.Jets.Lemma41

/-!
# The spectral data of Section 4.1 exist along every convergent solution
-/

@[expose] public section


open Set Filter Topology Asymptotics WithLp
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {n : ℕ} {S : OMinimal} {F : Point n → ℝ} {O B : Set (Point n)}

/-! ### The Jacobian `J = -q D²F` -/

theorem Jop_apply (hF : AnalyticOnNhd ℝ F O) {p : Point n × ℝ} (hp : p.1 ∈ O) (v : Point n) :
    Jop F p v = -(p.2 • fderiv ℝ (gradient F) p.1 v) := by
  have h1 : HasFDerivAt (gradient F) (fderiv ℝ (gradient F) p.1) p.1 :=
    (analytic_gradient hF p.1 hp).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun p : Point n × ℝ => gradient F p.1)
      ((fderiv ℝ (gradient F) p.1).comp (ContinuousLinearMap.fst ℝ (Point n) ℝ)) p :=
    h1.comp p hasFDerivAt_fst
  have h3 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).smul h2).neg
  show fderiv ℝ (velocity F) p (v, 0) = _
  rw [show fderiv ℝ (velocity F) p = _ from h3.fderiv]
  simp

theorem inner_hessian (hF : AnalyticOnNhd ℝ F O) {x : Point n} (hx : x ∈ O) (v w : Point n) :
    ⟪fderiv ℝ (gradient F) x v, w⟫ = fderiv ℝ (fderiv ℝ F) x v w := by
  have h1 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    (hF.fderiv x hx).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (gradient F) ((riesz n).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
    (riesz n).hasFDerivAt.comp x h1
  rw [h2.fderiv]
  show ⟪(InnerProductSpace.toDual ℝ (Point n)).symm (fderiv ℝ (fderiv ℝ F) x v), w⟫ = _
  simp

theorem Jop_symmetric (hF : AnalyticOnNhd ℝ F O) {p : Point n × ℝ} (hp : p.1 ∈ O) :
    (Jop F p : Point n →ₗ[ℝ] Point n).IsSymmetric := by
  intro v w
  show ⟪Jop F p v, w⟫ = ⟪v, Jop F p w⟫
  have hsymm : IsSymmSndFDerivAt ℝ F p.1 :=
    ((hF p.1 hp).contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  rw [Jop_apply hF hp, Jop_apply hF hp, inner_neg_left, inner_neg_right, inner_smul_left,
    inner_smul_right, inner_hessian hF hp, real_inner_comm, inner_hessian hF hp, hsymm.eq v w]
  simp

/-! ### Eigenvalues and scales as functions of the state -/

/-- The `a`-th ordered eigenvalue of `J(q,x)`. -/
def eigOf (F : Point n → ℝ) (a : Fin n) (p : Point n × ℝ) : ℝ := ordEig (Jop F p) a

/-- The scale `a_i(q,x)`: `1` for `i = 0`, otherwise the modulus of a chosen eigenvalue. -/
def scaleOf (F : Point n → ℝ) (c : ℕ → Fin n) (i : ℕ) (p : Point n × ℝ) : ℝ :=
  if i = 0 then 1 else |eigOf F (c i) p|

theorem scaleOf_zero (F : Point n → ℝ) (c : ℕ → Fin n) (p : Point n × ℝ) : scaleOf F c 0 p = 1 := by
  simp [scaleOf]

theorem scaleOf_nonneg (F : Point n → ℝ) (c : ℕ → Fin n) (i : ℕ) (p : Point n × ℝ) :
    0 ≤ scaleOf F c i p := by
  unfold scaleOf; split_ifs <;> positivity

theorem ordEig_zero (a : Fin n) : ordEig (0 : Point n →L[ℝ] Point n) a = 0 := by
  have h : IsEigenframe (0 : Point n →L[ℝ] Point n) (EuclideanSpace.basisFun (Fin n) ℝ) 0 :=
    ⟨OrthonormalBasis.orthonormal _, fun a => by simp, fun _ _ _ => le_rfl⟩
  exact (congrFun h.eq_ordEig a).symm

theorem abs_ordEig_le {T : Point n →L[ℝ] Point n} (h : (T : Point n →ₗ[ℝ] Point n).IsSymmetric)
    (a : Fin n) : |ordEig T a| ≤ ‖T‖ := by
  have h0 : ((0 : Point n →L[ℝ] Point n) : Point n →ₗ[ℝ] Point n).IsSymmetric := fun v w => by
    show ⟪(0 : Point n), w⟫ = ⟪v, (0 : Point n)⟫
    rw [inner_zero_left, inner_zero_right]
  have h1 := abs_ordEig_sub_le h h0 a
  rwa [ordEig_zero, sub_zero, sub_zero] at h1

theorem continuousOn_eigOf (hF : AnalyticOnNhd ℝ F O) (a : Fin n) :
    ContinuousOn (eigOf F a) (O ×ˢ univ) := by
  have hJ : ContinuousOn (Jop F) (O ×ˢ (univ : Set ℝ)) := by
    intro p hp
    have h1 : ContinuousAt (fderiv ℝ (velocity F)) p := ((analytic_velocity hF).fderiv p hp).continuousAt
    exact (h1.clm_comp continuousAt_const).continuousWithinAt
  intro p hp
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun r => ‖Jop F r - Jop F p‖) (𝓝[O ×ˢ univ] p) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (hJ p hp)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Real.dist_eq]
  exact abs_ordEig_sub_le (Jop_symmetric hF hr.1) (Jop_symmetric hF hp.1) a

theorem continuousOn_scaleOf (hF : AnalyticOnNhd ℝ F O) (c : ℕ → Fin n) (i : ℕ) :
    ContinuousOn (scaleOf F c i) (O ×ˢ univ) := by
  by_cases hi : i = 0
  · subst hi
    exact continuousOn_const.congr fun p _ => scaleOf_zero F c p
  · have : scaleOf F c i = fun p => |eigOf F (c i) p| := by funext p; simp [scaleOf, hi]
    rw [this]
    exact (continuousOn_eigOf hF (c i)).abs

/-- A definable eigenframe of `J` on a ball, with the ordered eigenvalues. -/
theorem exists_frame_on_ball (hn : 0 < n) (hB : IsOpen B) (hF : AnalyticOnNhd ℝ F B)
    (hFd : S.DefScalar B F) :
    ∃ R : Point n × ℝ → Fin n → Point n, Dfn S R ∧
      (∀ a, Dfn S ((B ×ˢ (univ : Set ℝ)).indicator (eigOf F a))) ∧
      ∀ p : Point n × ℝ, p.1 ∈ B → IsEigenframe (Jop F p) (R p) (fun a => eigOf F a p) := by
  classical
  let T : Point n × ℝ → Point n →L[ℝ] Point n := fun p => if p.1 ∈ B then Jop F p else 0
  have hT : Dfn S fun y : (Point n × ℝ) × Point n => T y.1 y.2 := by
    refine (congrArg (Dfn S) (funext fun y => ?_)).mpr (dfn_spaceDeriv hn hB hF hFd 1)
    by_cases hy : y.1.1 ∈ B
    · have hy' : y.1 ∈ B ×ˢ (univ : Set ℝ) := ⟨hy, mem_univ _⟩
      rw [indicator_of_mem hy', spaceDeriv_one]
      simp [T, hy]
    · have hy' : y.1 ∉ B ×ˢ (univ : Set ℝ) := fun h => hy h.1
      rw [indicator_of_notMem hy']
      simp [T, hy]
  obtain ⟨R, hR, hRe, hframe⟩ := exists_dfn_eigenframe hT
  have hTB : ∀ p : Point n × ℝ, p.1 ∈ B → T p = Jop F p := fun p hp => by simp [T, hp]
  refine ⟨R, hR, fun a => ?_, fun p hp => ?_⟩
  · have h1 := Dfn.ite (defP_prod_univ (S.domain hFd)) (hRe a) (Dfn.const (S := S) (0:ℝ))
    refine (congrArg (Dfn S) (funext fun p => ?_)).mpr h1
    by_cases hp : p ∈ B ×ˢ (univ : Set ℝ)
    · rw [indicator_of_mem hp, ite_eq_left hp]
      have hs := Jop_symmetric hF hp.1
      rw [← hTB p hp.1] at hs
      rw [(hframe p hs).2 a, hTB p hp.1]
      rfl
    · rw [indicator_of_notMem hp, ite_eq_right hp]
  · have hs := Jop_symmetric hF hp
    rw [← hTB p hp] at hs
    have := (hframe p hs).1
    rwa [hTB p hp] at this

/-! ### Assembly -/

section along
variable {x : ℝ → Point n} {xs : Point n}

theorem tendsto_logTime (hlim : Tendsto x atTop (𝓝 xs)) : Tendsto (logTime x) atTop (𝓝 xs) :=
  hlim.comp tendsto_exp_sub_one

/-- `J` grows at most like `q` along a convergent solution. -/
theorem Jop_isBigO (hF : AnalyticOnNhd ℝ F O) (hO : IsOpen O) (hxs : xs ∈ O)
    (hlim : Tendsto x atTop (𝓝 xs)) : (fun s => Jop F (state x s)) =O[atTop] Real.exp := by
  have h1 : Tendsto (fun s => ‖fderiv ℝ (gradient F) (logTime x s)‖) atTop
      (𝓝 ‖fderiv ℝ (gradient F) xs‖) :=
    (((analytic_gradient hF).fderiv xs hxs).continuousAt.tendsto.comp (tendsto_logTime hlim)).norm
  refine IsBigO.of_bound (‖fderiv ℝ (gradient F) xs‖ + 1) ?_
  filter_upwards [h1.eventually_lt_const (lt_add_one _),
    (tendsto_logTime hlim).eventually (hO.mem_nhds hxs)] with s h2 h3
  have h4 : ∀ v, ‖Jop F (state x s) v‖ ≤ (‖fderiv ℝ (gradient F) xs‖ + 1) * Real.exp s * ‖v‖ := by
    intro v
    rw [Jop_apply hF h3, norm_neg, norm_smul]
    show ‖Real.exp s‖ * ‖fderiv ℝ (gradient F) (logTime x s) v‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_pos s).le]
    have h5 := (fderiv ℝ (gradient F) (logTime x s)).le_opNorm v
    calc Real.exp s * ‖fderiv ℝ (gradient F) (logTime x s) v‖
        ≤ Real.exp s * ((‖fderiv ℝ (gradient F) xs‖ + 1) * ‖v‖) := by
          gcongr
          exact h5.trans (mul_le_mul_of_nonneg_right h2.le (norm_nonneg _))
      _ = _ := by ring
  rw [Real.norm_of_nonneg (Real.exp_pos s).le]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) h4

/-- **Section 4.1 along a convergent solution.** There are block numbers, scales, an
eigenframe with limit `Rs` and limits `As` as in (4.1)-(4.3). -/
theorem exists_spectralTail (hn : 0 < n) (hF : AnalyticOnNhd ℝ F O) (hO : IsOpen O)
    (hx : IsFlowLine F O x) (hxs : xs ∈ O) (hlim : Tendsto x atTop (𝓝 xs)) (hB : IsOpen B)
    (hBO : B ⊆ O) (hxsB : xs ∈ B) (hFd : S.DefScalar B F) (hT : Tame S x) :
    ∃ (m : ℕ) (blk : Fin n → ℕ) (c : ℕ → Fin n) (As : Fin n → ℝ) (R : Fin n → ℝ → Point n)
      (Rs : Fin n → Point n), m ≤ n ∧
      SpectralTail n m (fun j s => spaceDeriv F j (state x s)) (fun s => Jop F (state x s))
        R (fun a s => eigOf F a (state x s)) blk (fun i s => scaleOf F c i (state x s)) Rs As ∧
      (∀ i ≤ m, i ≠ 0 → blk (c i) = i ∧
        Tendsto (fun s => scaleOf F c i (state x s)) atTop atTop) ∧
      (∀ a, blk a = 0 ↔ ∃ L : ℝ, Tendsto (fun s => eigOf F a (state x s)) atTop (𝓝 L)) ∧
      (∀ i ≤ m, ∃ χ ∈ Icc (0:ℝ) 1, Tendsto (fun s => deriv (fun s => scaleOf F c i (state x s)) s /
        scaleOf F c i (state x s)) atTop (𝓝 χ)) ∧
      (∀ i, Obs S x fun s => scaleOf F c i (state x s)) := by
  have hFB : AnalyticOnNhd ℝ F B := hF.mono hBO
  obtain ⟨Rf, hRf, heig, hframe⟩ := exists_frame_on_ball hn hB hFB hFd
  have hxB : ∀ᶠ s in atTop, logTime x s ∈ B := (tendsto_logTime hlim).eventually (hB.mem_nhds hxsB)
  let mu : Fin n → ℝ → ℝ := fun a s => eigOf F a (state x s)
  let R : Fin n → ℝ → Point n := fun a s => Rf (state x s) a
  have hmu : ∀ a, Obs S x (mu a) := fun a => by
    refine (Obs.of_dfn (heig a)).congr ?_
    filter_upwards [hxB] with s hs
    exact indicator_of_mem (show state x s ∈ B ×ˢ (univ : Set ℝ) from ⟨hs, mem_univ _⟩) _
  have hexp : ∀ a, mu a =O[atTop] Real.exp := fun a => by
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) (Jop_isBigO hF hO hxs hlim)
    filter_upwards [hxB] with s hs
    rw [one_mul, Real.norm_eq_abs]
    exact abs_ordEig_le (Jop_symmetric hF (hBO hs)) a
  obtain ⟨m, blk, c, As, hmn, hblk, hinf, hgap, hder, hquot, hne, hzero, hχ⟩ :=
    exists_blocks hn hT hmu hexp
  have hsc : ∀ i, scaleFn mu c i = fun s => scaleOf F c i (state x s) := fun i => by
    funext s; rfl
  simp only [hsc] at hinf hgap hder hquot hχ
  have hsc1 : ∀ i ≤ m, ∀ᶠ s in atTop, 1 ≤ scaleOf F c i (state x s) := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; exact Eventually.of_forall fun s => (scaleOf_zero F c _).ge
    · exact (hinf i hi h0).2.eventually_ge_atTop 1
  -- the frame converges
  have hRobs : ∀ a i, Obs S x fun s => R a s i := fun a i =>
    Obs.of_dfn (Υ := fun p => Rf p a i) (((Dfn.apply a).comp hRf).coordinate i)
  have horth : ∀ᶠ s in atTop, Orthonormal ℝ fun a => R a s := by
    filter_upwards [hxB] with s hs using (hframe (state x s) hs).orthonormal
  have hRlim : ∀ a i, ∃ r : ℝ, Tendsto (fun s => R a s i) atTop (𝓝 r) := fun a i => by
    refine (hRobs a i).limit_of_bounded hT (C := 1) ?_
    filter_upwards [horth] with s hs
    have h1 : ‖R a s‖ = 1 := hs.1 a
    rw [← h1]
    exact PiLp.norm_apply_le (R a s) i
  choose r hr using hRlim
  refine ⟨m, blk, c, As, R, fun a => toLp 2 (r a), hmn, ?_, hinf, hzero, hχ, fun i => ?_⟩
  · refine
      { L_zero := fun s => spaceDeriv_zero F _
        L_succ := fun j => ?_
        orth := horth
        eig := ?_
        R_smooth := fun N a => ?_
        lam_smooth := fun N a => (hmu a).contDiffAt hT N
        R_lim := fun a => ?_
        R_deriv := fun a i j => (hRobs a i).iteratedDeriv_tendsto_zero hT (hr a i) j
        blk_le := hblk
        sc_zero := fun s => scaleOf_zero F c _
        sc_ge := hsc1
        sc_gap := hgap
        lam_bigO := hder
        lam_lim := hquot
        As_ne := hne }
    · filter_upwards [eventually_gt_atTop 0] with s hs using hx.spaceDeriv_deriv hF j hs
    · filter_upwards [hxB] with s hs a using (hframe (state x s) hs).apply a
    · have h1 : ∀ i, ∀ᶠ s in atTop, ContDiffAt ℝ N (fun s => R a s i) s := fun i =>
        (hRobs a i).contDiffAt hT N
      filter_upwards [eventually_all.2 h1] with s hs using contDiffAt_euclidean.2 hs
    · have h1 : Tendsto (fun s => (R a s).ofLp) atTop (𝓝 (r a)) := tendsto_pi_nhds.2 (hr a)
      exact ((PiLp.continuous_toLp 2 _).tendsto (r a)).comp h1
  · rw [← hsc i]; exact obs_scaleFn hmu c i

end along
end LinearFlow
