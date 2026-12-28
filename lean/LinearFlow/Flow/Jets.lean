module

public import LinearFlow.Flow.Obs
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The functions `f_j` of Section 4.2

On the state space `Point n × ℝ` (points `p = (x, q)`) the flow has the velocity
`field F p = (-q ∇F(x), q)`. We put `f_0 (x,q) = x` and `f_{j+1} = (q ∂_q + f·∇_x) f_j`,
which is the derivative of `f_j` in the direction `field F`.
-/

@[expose] public section


open Set WithLp Filter Topology
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal

noncomputable section
namespace LinearFlow

variable {n : ℕ}

/-- The autonomous vector field of the state `(x,q)` in the time `s = log q`. -/
def field (F : Point n → ℝ) (p : Point n × ℝ) : Point n × ℝ := (velocity F p, p.2)

/-- `f_0(q,x) = x`, `f_{j+1} = (q ∂_q + f·∇_x) f_j`. -/
def jet (F : Point n → ℝ) : ℕ → Point n × ℝ → Point n
  | 0 => fun p => p.1
  | j + 1 => fun p => fderiv ℝ (jet F j) p (field F p)

/-- `D_x f_j (p)`, the derivative of `f_j` in the space variables. -/
def spaceDeriv (F : Point n → ℝ) (j : ℕ) (p : Point n × ℝ) : Point n →L[ℝ] Point n :=
  (fderiv ℝ (jet F j) p).comp (ContinuousLinearMap.inl ℝ (Point n) ℝ)

/-- `J(q,x) = D_x f(q,x)`, equation (2.2). -/
def Jop (F : Point n → ℝ) (p : Point n × ℝ) : Point n →L[ℝ] Point n :=
  (fderiv ℝ (velocity F) p).comp (ContinuousLinearMap.inl ℝ (Point n) ℝ)

section analytic
variable {F : Point n → ℝ} {O : Set (Point n)}

/-- The Riesz isomorphism as a real linear map. -/
def riesz (n : ℕ) : (Point n →L[ℝ] ℝ) →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun l => (InnerProductSpace.toDual ℝ (Point n)).symm l
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c a => by simp }

theorem gradient_eq_riesz (F : Point n → ℝ) (x : Point n) :
    gradient F x = riesz n (fderiv ℝ F x) := rfl

theorem analytic_gradient (hF : AnalyticOnNhd ℝ F O) : AnalyticOnNhd ℝ (gradient F) O :=
  fun x hx => ((riesz n).analyticAt _).comp (hF.fderiv x hx)

theorem _root_.AnalyticAt.clmApply {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {f : E → G →L[ℝ] H} {g : E → G} {x : E} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) : AnalyticAt ℝ (fun y => f y (g y)) x :=
  AnalyticAt.comp (g := fun p : (G →L[ℝ] H) × G => p.1 p.2) (f := fun y => (f y, g y))
    ((ContinuousLinearMap.id ℝ (G →L[ℝ] H)).analyticAt_bilinear (f x, g x)) (hf.prod hg)

theorem analytic_velocity (hF : AnalyticOnNhd ℝ F O) :
    AnalyticOnNhd ℝ (velocity F) (O ×ˢ univ) := by
  intro p hp
  have h1 : AnalyticAt ℝ (fun p : Point n × ℝ => gradient F p.1) p :=
    AnalyticAt.comp (g := gradient F) (f := Prod.fst) (analytic_gradient hF p.1 hp.1) analyticAt_fst
  exact (analyticAt_snd.smul h1).neg

theorem analytic_field (hF : AnalyticOnNhd ℝ F O) :
    AnalyticOnNhd ℝ (field F) (O ×ˢ univ) :=
  fun p hp => (analytic_velocity hF p hp).prod analyticAt_snd

theorem analytic_jet (hF : AnalyticOnNhd ℝ F O) (j : ℕ) :
    AnalyticOnNhd ℝ (jet F j) (O ×ˢ univ) := by
  induction j with
  | zero => exact fun p _ => analyticAt_fst
  | succ j ih => exact fun p hp => (ih.fderiv p hp).clmApply (analytic_field hF p hp)

theorem jet_one (F : Point n → ℝ) : jet F 1 = velocity F := by
  funext p
  show fderiv ℝ (fun p : Point n × ℝ => p.1) p (field F p) = _
  rw [fderiv_fst]
  rfl

theorem spaceDeriv_zero (F : Point n → ℝ) (p : Point n × ℝ) :
    spaceDeriv F 0 p = ContinuousLinearMap.id ℝ _ := by
  ext1 v
  show fderiv ℝ (fun p : Point n × ℝ => p.1) p (v, 0) = v
  rw [fderiv_fst]
  rfl

theorem spaceDeriv_one (F : Point n → ℝ) (p : Point n × ℝ) : spaceDeriv F 1 p = Jop F p := by
  unfold spaceDeriv Jop
  rw [jet_one]

/-- The directional derivative of the field in a space direction has no clock component. -/
theorem fderiv_field_inl (hF : AnalyticOnNhd ℝ F O) {p : Point n × ℝ} (hp : p.1 ∈ O) (v : Point n) :
    fderiv ℝ (field F) p (v, 0) = (Jop F p v, 0) := by
  have h1 : HasFDerivAt (velocity F) (fderiv ℝ (velocity F) p) p :=
    (analytic_velocity hF p ⟨hp, mem_univ _⟩).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (field F) _ p := h1.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  rw [h2.fderiv]
  rfl

/-- The recursion for `D_x f_j` before restriction to a trajectory: the derivative of
`f_{j+1}` in a space direction. -/
theorem spaceDeriv_succ (hF : AnalyticOnNhd ℝ F O) (j : ℕ) {p : Point n × ℝ} (hp : p.1 ∈ O)
    (v : Point n) :
    spaceDeriv F (j + 1) p v =
      fderiv ℝ (fderiv ℝ (jet F j)) p (field F p) (v, 0) + spaceDeriv F j p (Jop F p v) := by
  have hp' : p ∈ O ×ˢ (univ : Set ℝ) := ⟨hp, mem_univ _⟩
  have hj := analytic_jet hF j p hp'
  have h1 : HasFDerivAt (fderiv ℝ (jet F j)) (fderiv ℝ (fderiv ℝ (jet F j)) p) p :=
    hj.fderiv.differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (field F) (fderiv ℝ (field F) p) p :=
    (analytic_field hF p hp').differentiableAt.hasFDerivAt
  have h3 := h1.clm_apply h2
  have hsymm : IsSymmSndFDerivAt ℝ (jet F j) p :=
    (hj.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  show fderiv ℝ (fun p => fderiv ℝ (jet F j) p (field F p)) p (v, 0) = _
  rw [h3.fderiv]
  show fderiv ℝ (jet F j) p (fderiv ℝ (field F) p (v, 0)) +
    fderiv ℝ (fderiv ℝ (jet F j)) p (v, 0) (field F p) = _
  rw [fderiv_field_inl hF hp, hsymm.eq (v, 0) (field F p), add_comm]
  rfl

end analytic

section along
variable {F : Point n → ℝ} {O : Set (Point n)} {x : ℝ → Point n}

theorem IsFlowLine.logTime_mem (h : IsFlowLine F O x) {s : ℝ} (hs : 0 ≤ s) : logTime x s ∈ O :=
  h.mem _ (by linarith [Real.add_one_le_exp s])

theorem IsFlowLine.hasDerivAt_state (h : IsFlowLine F O x) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (state x) (field F (state x s)) s := h.state_deriv hs

/-- Along a solution `f_j(q, x(s))` has the derivative `f_{j+1}(q, x(s))`. -/
theorem IsFlowLine.jet_deriv (h : IsFlowLine F O x) (hF : AnalyticOnNhd ℝ F O) (j : ℕ) {s : ℝ}
    (hs : 0 < s) :
    HasDerivAt (fun s => jet F j (state x s)) (jet F (j + 1) (state x s)) s := by
  have hp : state x s ∈ O ×ˢ (univ : Set ℝ) := ⟨h.logTime_mem hs.le, mem_univ _⟩
  exact (analytic_jet hF j _ hp).differentiableAt.hasFDerivAt.comp_hasDerivAt s
    (h.hasDerivAt_state hs)

/-- Equation used in Lemma 4.1: `D_x f_{j+1} = (D_x f_j)' + D_x f_j ∘ J` along a solution. -/
theorem IsFlowLine.spaceDeriv_deriv (h : IsFlowLine F O x) (hF : AnalyticOnNhd ℝ F O) (j : ℕ)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => spaceDeriv F j (state x s))
      (spaceDeriv F (j + 1) (state x s) -
        (spaceDeriv F j (state x s)).comp (Jop F (state x s))) s := by
  have hpO : (state x s).1 ∈ O := h.logTime_mem hs.le
  have hp : state x s ∈ O ×ˢ (univ : Set ℝ) := ⟨hpO, mem_univ _⟩
  have h1 : HasDerivAt (fun s => fderiv ℝ (jet F j) (state x s))
      (fderiv ℝ (fderiv ℝ (jet F j)) (state x s) (field F (state x s))) s :=
    (analytic_jet hF j _ hp).fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt s
      (h.hasDerivAt_state hs)
  have h2 := h1.clm_comp (hasDerivAt_const s (ContinuousLinearMap.inl ℝ (Point n) ℝ))
  refine h2.congr_deriv ?_
  ext1 v
  have h3 := spaceDeriv_succ hF j hpO v
  have h4 : (spaceDeriv F (j + 1) (state x s) -
      (spaceDeriv F j (state x s)).comp (Jop F (state x s))) v =
      spaceDeriv F (j + 1) (state x s) v - spaceDeriv F j (state x s) (Jop F (state x s) v) := rfl
  rw [h4, h3]
  simp

theorem IsFlowLine.iteratedDeriv_logTime (h : IsFlowLine F O x) (hF : AnalyticOnNhd ℝ F O) (j : ℕ)
    {s : ℝ} (hs : 0 < s) : iteratedDeriv j (logTime x) s = jet F j (state x s) := by
  induction j generalizing s with
  | zero => simp [jet, state]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have : iteratedDeriv j (logTime x) =ᶠ[𝓝 s] fun s => jet F j (state x s) := by
      filter_upwards [Ioi_mem_nhds hs] with r hr using ih hr
    rw [this.deriv_eq]
    exact (h.jet_deriv hF j hs).deriv

end along

/-! ### Definability of the jets on a ball -/

section definable
variable {S : OMinimal} {F : Point n → ℝ} {B : Set (Point n)}

/-- A directional derivative of a definable function on an open set is definable. -/
theorem dfn_directional {Y : Type*} [Coord Y] {f : Point n × ℝ → Point n} (hB : IsOpen B)
    (hf : ∀ p ∈ B ×ˢ (univ : Set ℝ), DifferentiableAt ℝ f p)
    (hfd : Dfn S ((B ×ˢ (univ : Set ℝ)).indicator f)) (hBd : S.DefSet B)
    {base : Y → Point n × ℝ} {dir : Y → Point n × ℝ} (hb : Dfn S base) (hd : Dfn S dir) :
    Dfn S fun y => (B ×ˢ (univ : Set ℝ)).indicator (fun p => fderiv ℝ f p (dir y)) (base y) := by
  classical
  let G := (B ×ˢ (univ : Set ℝ)).indicator f
  have h1 : ∀ i, Dfn S fun y => deriv (fun t : ℝ =>
      G ((base y).1 + t • (dir y).1, (base y).2 + t * (dir y).2) i) 0 := by
    intro i
    apply Dfn.deriv_zero (G := fun y t => G ((base y).1 + t • (dir y).1, (base y).2 + t * (dir y).2) i)
    have hb' : Dfn S fun p : Y × ℝ => base p.1 := hb.comp Dfn.fst
    have hd' : Dfn S fun p : Y × ℝ => dir p.1 := hd.comp Dfn.fst
    have h3 : Dfn S fun p : Y × ℝ =>
        (((base p.1).1 + p.2 • (dir p.1).1, (base p.1).2 + p.2 * (dir p.1).2) : Point n × ℝ) := by
      fun_prop
    exact (hfd.comp h3).coordinate i
  have hmem : DefP S fun y => (base y).1 ∈ B :=
    (show DefP S fun x => x ∈ B from hBd).comp (Dfn.fst.comp hb)
  have h2 : Dfn S fun y => if (base y).1 ∈ B then (toLp 2 fun i => deriv (fun t : ℝ =>
      G ((base y).1 + t • (dir y).1, (base y).2 + t * (dir y).2) i) 0 : Point n) else 0 :=
    Dfn.ite hmem (Dfn.point fun i => by simpa using h1 i) (Dfn.const 0)
  refine (congrArg (Dfn S) (funext fun y => ?_)).mpr h2
  by_cases hy : (base y).1 ∈ B
  · have hyp : base y ∈ B ×ˢ (univ : Set ℝ) := ⟨hy, mem_univ _⟩
    rw [indicator_of_mem hyp, ite_eq_left hy]
    have hline : HasDerivAt (fun t : ℝ => (((base y).1 + t • (dir y).1,
        (base y).2 + t * (dir y).2) : Point n × ℝ)) (dir y) 0 := by
      have ha := ((hasDerivAt_id' (0:ℝ)).smul_const (dir y).1).const_add (base y).1
      have hb := ((hasDerivAt_id' (0:ℝ)).mul_const (dir y).2).const_add (base y).2
      simpa using ha.prodMk hb
    have h0 : (((base y).1 + (0:ℝ) • (dir y).1, (base y).2 + 0 * (dir y).2) : Point n × ℝ) =
        base y := by simp
    have hopen : IsOpen (B ×ˢ (univ : Set ℝ)) := hB.prod isOpen_univ
    have hG : HasFDerivAt G (fderiv ℝ f (base y))
        (((base y).1 + (0:ℝ) • (dir y).1, (base y).2 + 0 * (dir y).2) : Point n × ℝ) := by
      rw [h0]
      refine (hf _ hyp).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hyp] with z hz using indicator_of_mem hz _
    have h4 := hG.comp_hasDerivAt 0 hline
    ext i
    exact ((EuclideanSpace.proj i : Point n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h4).deriv.symm
  · have hyp : base y ∉ B ×ˢ (univ : Set ℝ) := fun h => hy h.1
    rw [indicator_of_notMem hyp, ite_eq_right hy]

theorem defP_prod_univ (hBd : S.DefSet B) :
    DefP S fun p : Point n × ℝ => p ∈ B ×ˢ (univ : Set ℝ) :=
  ((show DefP S fun x => x ∈ B from hBd).comp Dfn.fst).congr fun p => by simp

/-- The functions `f_j` are definable on a ball on which `F` is definable. -/
theorem dfn_jet (hn : 0 < n) (hB : IsOpen B) (hF : AnalyticOnNhd ℝ F B)
    (hFd : S.DefScalar B F) (j : ℕ) : Dfn S ((B ×ˢ (univ : Set ℝ)).indicator (jet F j)) := by
  classical
  have hBd : S.DefSet B := S.domain hFd
  have hC1 : ContDiffOn ℝ 1 F B := fun x hx => (hF x hx).contDiffAt.contDiffWithinAt
  induction j with
  | zero =>
    have h := Dfn.ite (defP_prod_univ hBd) Dfn.fst (Dfn.const (S := S) (X := Point n × ℝ) (0 : Point n))
    refine (congrArg (Dfn S) (funext fun y => ?_)).mpr h
    by_cases hy : y ∈ B ×ˢ (univ : Set ℝ)
    · rw [indicator_of_mem hy, ite_eq_left hy]; rfl
    · rw [indicator_of_notMem hy, ite_eq_right hy]
  | succ j ih =>
    have hdir : Dfn S fun p : Point n × ℝ => ((-(p.2 • B.indicator (gradient F) p.1), p.2) : Point n × ℝ) :=
      (dfn_velocity hn hB hC1 hFd).prodMk Dfn.snd
    have h := dfn_directional (Y := Point n × ℝ) hB
      (fun p hp => (analytic_jet hF j p hp).differentiableAt) ih hBd Dfn.id hdir
    refine (congrArg (Dfn S) (funext fun y => ?_)).mpr h
    by_cases hy : y ∈ B ×ˢ (univ : Set ℝ)
    · rw [indicator_of_mem hy, indicator_of_mem hy, indicator_of_mem hy.1]; rfl
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]

/-- So are the derivatives `D_x f_j(p) ξ`, jointly in `(p, ξ)`. -/
theorem dfn_spaceDeriv (hn : 0 < n) (hB : IsOpen B) (hF : AnalyticOnNhd ℝ F B)
    (hFd : S.DefScalar B F) (j : ℕ) :
    Dfn S fun y : (Point n × ℝ) × Point n =>
      (B ×ˢ (univ : Set ℝ)).indicator (fun p => spaceDeriv F j p y.2) y.1 :=
  dfn_directional (Y := (Point n × ℝ) × Point n) hB
    (fun p hp => (analytic_jet hF j p hp).differentiableAt) (dfn_jet hn hB hF hFd j)
    (S.domain hFd) (base := fun y => y.1) (dir := fun y => (y.2, 0)) Dfn.fst (by fun_prop)

end definable

end LinearFlow
