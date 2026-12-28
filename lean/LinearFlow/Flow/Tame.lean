module

public import LinearFlow.Defs
public import LinearFlow.Def.Deriv
public import DefinableGradient.GradientDef
public import DefinableGradient.ObservationOriginalExtension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Proposition 2.1: definable observations along a gradient trajectory

Time is measured by `s = log (1 + t)`. The state is the pair `(x, q)` with `q = 1 + t = e ^ s`.
`Tame S x` collects what non-oscillation gives for one trajectory. Everything
after this file uses the trajectory only through this structure.
-/

@[expose] public section


open Set WithLp Filter Topology
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal

noncomputable section
namespace LinearFlow

variable {n : ℕ}

/-- The trajectory in the variable `s = log (1 + t)`. -/
def logTime (x : ℝ → Point n) (s : ℝ) : Point n := x (Real.exp s - 1)

/-- The state `(x, q)` at logarithmic time `s`. -/
def state (x : ℝ → Point n) (s : ℝ) : Point n × ℝ := (logTime x s, Real.exp s)

/-- The velocity `f(q,x) = -q ∇F(x)` in the variable `s`, equation (2.2). -/
def velocity (F : Point n → ℝ) (p : Point n × ℝ) : Point n := -(p.2 • gradient F p.1)

theorem tendsto_exp_sub_one : Tendsto (fun s : ℝ => Real.exp s - 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ Real.tendsto_exp_atTop

theorem IsFlowLine.hasDerivAt {F : Point n → ℝ} {O : Set (Point n)} {x : ℝ → Point n}
    (h : IsFlowLine F O x) {t : ℝ} (ht : 0 < t) : HasDerivAt x (-gradient F (x t)) t :=
  (h.deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem IsFlowLine.logTime_deriv {F : Point n → ℝ} {O : Set (Point n)} {x : ℝ → Point n}
    (h : IsFlowLine F O x) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (logTime x) (velocity F (state x s)) s := by
  have h1 : 0 < Real.exp s - 1 := by linarith [Real.add_one_lt_exp hs.ne']
  have h2 : HasDerivAt (fun s => Real.exp s - 1) (Real.exp s) s := (Real.hasDerivAt_exp s).sub_const 1
  have h3 := (h.hasDerivAt h1).scomp s h2
  simpa [velocity, state, logTime, smul_neg] using! h3

theorem IsFlowLine.state_deriv {F : Point n → ℝ} {O : Set (Point n)} {x : ℝ → Point n}
    (h : IsFlowLine F O x) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (state x) (velocity F (state x s), Real.exp s) s :=
  (h.logTime_deriv hs).prodMk (Real.hasDerivAt_exp s)

/-- What non-oscillation gives along one trajectory: parts (a) and (c) of Proposition 2.1. -/
structure Tame (S : OMinimal) (x : ℝ → Point n) : Prop where
  decided : ∀ P : Point n × ℝ → Prop, DefP S P →
    (∀ᶠ s in atTop, P (state x s)) ∨ (∀ᶠ s in atTop, ¬ P (state x s))
  deriv : ∀ Υ : Point n × ℝ → ℝ, Dfn S Υ → ∃ Υ' : Point n × ℝ → ℝ, Dfn S Υ' ∧
    ∀ᶠ s in atTop, HasDerivAt (fun s => Υ (state x s)) (Υ' (state x s)) s

theorem toPt_state (p : Point n × ℝ) : toPt p = Audit.pairL n p := rfl

theorem polyMap_fstCoord (a b : ℕ) : PolyMap (fstCoord a b) := first a b

theorem polyMap_last (a b : ℕ) : PolyMap (last a b) := second a b

section
variable {S : OMinimal} {F : Point n → ℝ} {O B : Set (Point n)} {x : ℝ → Point n}

/-- Proposition 2.1(a) in the variables `(x,q)`, from the verified clock adapter. -/
theorem decided_of_clock (hn : 0 < n) (hB : IsOpen B) (hF : ContDiffOn ℝ 1 F B)
    (hFd : S.DefScalar B F) (hx : IsFlowLine F O x) (hxB : ∀ᶠ t in atTop, x t ∈ B)
    {P : Point n × ℝ → Prop} (hP : DefP S P) :
    (∀ᶠ s in atTop, P (state x s)) ∨ (∀ᶠ s in atTop, ¬ P (state x s)) := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hxB
  let t₁ := max t₀ 1
  have h1 : (0:ℝ) < t₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  let g : Point (n + 1) → Point n × ℝ := fun z => (fstCoord n 1 z, (last n 1 z 0)⁻¹)
  have hg : Dfn S g := by
    have h1 : Dfn S (fstCoord n 1) := (polyMap_fstCoord n 1).dfn
    have h2 : Dfn S (last n 1) := (polyMap_last n 1).dfn
    exact h1.prodMk (h2.coordinate 0).inv
  have hA : S.DefSet {z | P (g z)} := hP.comp hg
  have key := Audit.test_decided S hn hB hF hFd h1.le
    (fun t ht => ht₀ t ((le_max_left _ _).trans ht)) (fun t ht => hx.hasDerivAt (h1.trans_le ht)) hA
  have he : ∀ s : ℝ, concatenate (x (Real.exp s - 1)) (singletonCoord (1 + (Real.exp s - 1))⁻¹) ∈
      {z | P (g z)} ↔ P (state x s) := by
    intro s
    simp only [mem_ofPred_eq, g, fstCoord_concat, last_concat]
    simp [state, logTime, singletonCoord]
  rcases key with h | h
  · left; filter_upwards [tendsto_exp_sub_one.eventually h] with s hs using (he s).1 hs
  · right; filter_upwards [tendsto_exp_sub_one.eventually h] with s hs using fun h => hs ((he s).2 h)

/-- The velocity of the state is definable near the tail of the trajectory. -/
theorem dfn_velocity (hn : 0 < n) (hB : IsOpen B) (hF : ContDiffOn ℝ 1 F B)
    (hFd : S.DefScalar B F) : Dfn S fun p : Point n × ℝ => -(p.2 • B.indicator (gradient F) p.1) := by
  have h : Dfn S (B.indicator (gradient F)) :=
    dfn_indicator (gradient_def S (n := ⟨n, hn⟩) hB hF hFd)
  fun_prop

/-- Proposition 2.1(c), one derivative. The curve stays in one piece of a finite definable
partition. On this piece the observation has a definable `C¹` extension to an open set. -/
theorem deriv_of_clock (hn : 0 < n) (hB : IsOpen B) (hF : ContDiffOn ℝ 1 F B)
    (hFd : S.DefScalar B F) (hx : IsFlowLine F O x) (hxB : ∀ᶠ t in atTop, x t ∈ B)
    {Υ : Point n × ℝ → ℝ} (hΥ : Dfn S Υ) :
    ∃ Υ' : Point n × ℝ → ℝ, Dfn S Υ' ∧
      ∀ᶠ s in atTop, HasDerivAt (fun s => Υ (state x s)) (Υ' (state x s)) s := by
  let f : Point (n + 1) → Point 1 := fun z => singletonCoord (Υ (toPt.symm z))
  have hsymm : Dfn S fun z : Point (n + 1) => ((fstCoord n 1 z, last n 1 z 0) : Point n × ℝ) :=
    (polyMap_fstCoord n 1).dfn.prodMk ((polyMap_last n 1).dfn.coordinate 0)
  have hf : Dfn S f := Dfn.point fun _ => hΥ.comp hsymm
  obtain ⟨𝓕, hpart, hfin, h𝓕⟩ := Observations.Pieces.charts (S := S) (Nat.succ_pos n) one_pos
    (show S.DefSet (univ : Set (Point (n + 1))) from Test.true_test S _)
    (hf.defMap (Test.true_test S _))
  -- the curve stays in one piece
  have hpiece : ∃ U ∈ 𝓕, ∀ᶠ s in atTop, toPt (state x s) ∈ U := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ U ∈ 𝓕, ∀ᶠ s in atTop, toPt (state x s) ∉ U := fun U hU => by
      have hdU : DefP S fun p : Point n × ℝ => toPt p ∈ U := by
        have : S.DefSet U := (h𝓕 U hU).1
        refine (congrArg S.DefSet ?_).mpr this
        ext z
        show toPt (toPt.symm z) ∈ U ↔ z ∈ U
        rw [Equiv.apply_symm_apply]
      exact (decided_of_clock hn hB hF hFd hx hxB hdU).resolve_left (not_eventually.2 (hcon U hU))
    obtain ⟨s, hs⟩ := ((eventually_all_finite hfin).2 h1).exists
    obtain ⟨U, ⟨hU, hsU⟩, _⟩ := hpart.2 (toPt (state x s)) (mem_univ _)
    exact hs U hU hsU
  obtain ⟨U, hU, hUs⟩ := hpiece
  obtain ⟨-, V, k, hVo, hVd, hUV, hk, hkc, hkf⟩ := h𝓕 U hU
  let w : Point n × ℝ → Point n × ℝ := fun p => (-(p.2 • B.indicator (gradient F) p.1), p.2)
  have hw : Dfn S w := (dfn_velocity hn hB hF hFd).prodMk Dfn.snd
  have hkt : Dfn S (V.indicator k) := dfn_indicator hk
  have hto : Dfn S fun p : Point n × ℝ => (toPt p : Point (n + 1)) := by
    have : PolyMap fun p : Point n × ℝ => (toPt p : Point (n + 1)) := by
      intro i
      refine (congrArg Term (funext fun p => ?_)).mpr (coord i)
      show toPt (toPt.symm p) i = _
      rw [Equiv.apply_symm_apply]
    exact this.dfn
  let Υ' : Point n × ℝ → ℝ := fun p =>
    deriv (fun t : ℝ => V.indicator k (toPt ((p.1 + t • (w p).1, p.2 + t * (w p).2))) 0) 0
  refine ⟨Υ', ?_, ?_⟩
  · apply Dfn.deriv_zero
      (G := fun (p : Point n × ℝ) t => V.indicator k (toPt ((p.1 + t • (w p).1, p.2 + t * (w p).2))) 0)
    have h1 : Dfn S fun p : (Point n × ℝ) × ℝ => (w p.1).1 := Dfn.fst.comp (hw.comp Dfn.fst)
    have h2 : Dfn S fun p : (Point n × ℝ) × ℝ => (w p.1).2 := Dfn.snd.comp (hw.comp Dfn.fst)
    have h3 : Dfn S fun p : (Point n × ℝ) × ℝ =>
        ((p.1.1 + p.2 • (w p.1).1, p.1.2 + p.2 * (w p.1).2) : Point n × ℝ) := by fun_prop
    exact (hkt.comp (hto.comp h3)).coordinate 0
  · obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hUs.and ((tendsto_exp_sub_one.eventually hxB).and
      (eventually_gt_atTop 0)))
    filter_upwards [eventually_gt_atTop s₀] with s hs
    obtain ⟨hsU, hsB, hs0⟩ := hs₀ s hs.le
    have hzV : toPt (state x s) ∈ V := hUV hsU
    have hkd : HasFDerivAt k (fderiv ℝ k (toPt (state x s))) (toPt (state x s)) :=
      ((hkc.differentiableOn one_ne_zero).differentiableAt (hVo.mem_nhds hzV)).hasFDerivAt
    have hwval : w (state x s) = (velocity F (state x s), Real.exp s) := by
      have hsB' : logTime x s ∈ B := hsB
      simp [w, state, velocity, indicator_of_mem hsB']
    -- the actual derivative
    have hz : HasDerivAt (fun s => (toPt (state x s) : Point (n+1)))
        (Audit.pairL n (velocity F (state x s), Real.exp s)) s := by
      simp only [toPt_state]
      exact (Audit.pairL n).hasFDerivAt.comp_hasDerivAt s (hx.state_deriv hs0)
    have h1 : HasDerivAt (fun s => k (toPt (state x s)))
        (fderiv ℝ k (toPt (state x s)) (Audit.pairL n (velocity F (state x s), Real.exp s))) s :=
      hkd.comp_hasDerivAt s hz
    have h1' := (EuclideanSpace.proj (0 : Fin 1) : Point 1 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s h1
    -- the definable expression has the same value
    have h2 : HasDerivAt (fun t : ℝ => (toPt (((state x s).1 + t • (w (state x s)).1,
        (state x s).2 + t * (w (state x s)).2) : Point n × ℝ) : Point (n+1)))
        (Audit.pairL n (w (state x s))) 0 := by
      have h3 : HasDerivAt (fun t : ℝ => (((state x s).1 + t • (w (state x s)).1,
          (state x s).2 + t * (w (state x s)).2) : Point n × ℝ)) (w (state x s)) 0 := by
        have ha := ((hasDerivAt_id' (0:ℝ)).smul_const (w (state x s)).1).const_add (state x s).1
        have hb := ((hasDerivAt_id' (0:ℝ)).mul_const (w (state x s)).2).const_add (state x s).2
        simpa using ha.prodMk hb
      simp only [toPt_state]
      exact (Audit.pairL n).hasFDerivAt.comp_hasDerivAt 0 h3
    have hz0 : (toPt (((state x s).1 + (0:ℝ) • (w (state x s)).1,
        (state x s).2 + 0 * (w (state x s)).2) : Point n × ℝ) : Point (n+1)) = toPt (state x s) := by
      simp
    have hind : V.indicator k =ᶠ[𝓝 (toPt (state x s))] k := by
      filter_upwards [hVo.mem_nhds hzV] with z hz using indicator_of_mem hz _
    have h4 : HasDerivAt (fun t : ℝ => V.indicator k (toPt (((state x s).1 + t • (w (state x s)).1,
        (state x s).2 + t * (w (state x s)).2) : Point n × ℝ)))
        (fderiv ℝ k (toPt (state x s)) (Audit.pairL n (w (state x s)))) 0 := by
      have h5 : HasFDerivAt (V.indicator k) (fderiv ℝ k (toPt (state x s)))
          (toPt (((state x s).1 + (0:ℝ) • (w (state x s)).1,
            (state x s).2 + 0 * (w (state x s)).2) : Point n × ℝ) : Point (n+1)) := by
        rw [hz0]; exact hkd.congr_of_eventuallyEq hind
      exact h5.comp_hasDerivAt 0 h2
    have h4' := (EuclideanSpace.proj (0 : Fin 1) : Point 1 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h4
    have hval : Υ' (state x s) =
        fderiv ℝ k (toPt (state x s)) (Audit.pairL n (velocity F (state x s), Real.exp s)) 0 := by
      rw [← hwval]; exact h4'.deriv
    rw [hval]
    refine h1'.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with r hr
    have hrU : toPt (state x r) ∈ U := (hs₀ r (le_of_lt hr)).1
    have := hkf hrU
    show Υ (state x r) = k (toPt (state x r)) 0
    rw [this]
    show Υ (state x r) = Υ (toPt.symm (toPt (state x r)))
    rw [Equiv.symm_apply_apply]

/-- A trajectory that ends in a ball on which `F` is definable and `C¹` is tame. -/
theorem tame_of_definable (hn : 0 < n) (hB : IsOpen B) (hF : ContDiffOn ℝ 1 F B)
    (hFd : S.DefScalar B F) (hx : IsFlowLine F O x) (hxB : ∀ᶠ t in atTop, x t ∈ B) :
    Tame S x :=
  ⟨fun _ hP => decided_of_clock hn hB hF hFd hx hxB hP,
   fun _ hΥ => deriv_of_clock hn hB hF hFd hx hxB hΥ⟩

end
end LinearFlow
