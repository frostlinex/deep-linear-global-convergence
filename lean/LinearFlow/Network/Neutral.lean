module

public import LinearFlow.Network.Pair
public import LinearFlow.Network.Family

/-!
# Two equations at the limit (Section 9.4)
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ} {L p r : ℕ}

/-- A curve `W(t)` that converges to a point in the domain of a frame, along which
`(1+t) D²F(W(t)) ≥ -ε(t)` with `ε(t) → 0`, and at whose limit the interior product vanishes. -/
structure Approach (X : Matrix (Fin (d 0)) (Fin p) ℝ) (Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ)
    (C : Matrix (Fin r) (Fin (d (L + 1))) ℝ) (ι : Matrix (Fin p) (Fin r) ℝ)
    (W : ℝ → Point (nPar d (L + 1))) (Ws : Point (nPar d (L + 1))) (ε : ℝ → ℝ) : Prop where
  depth : 1 ≤ L
  lim : Tendsto W atTop (𝓝 Ws)
  dom : Ws ∈ frameDom X C ι
  eps_nonneg : ∀ t, 0 ≤ ε t
  eps_lim : Tendsto ε atTop (𝓝 0)
  low : ∀ᶠ t in atTop, ∀ ξ, -(ε t * ‖ξ‖ ^ 2) ≤ (1 + t) *
    ⟪fderiv ℝ (gradient (loss X Y)) (W t) ξ, ξ⟫
  interior : rseg X (L + 1) (fac Ws) (kapW X C ι Ws) 1 L = 0

variable {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ}
  {C : Matrix (Fin r) (Fin (d (L + 1))) ℝ} {ι : Matrix (Fin p) (Fin r) ℝ}
  {W : ℝ → Point (nPar d (L + 1))} {Ws : Point (nPar d (L + 1))} {ε : ℝ → ℝ}

theorem continuousAt_fn {n : ℕ} {a b : Type*} [Fintype a] [Fintype b] {M : Point n → Matrix a b ℝ}
    {W : Point n} (h : PolyClosed.Mat (fun f => ContinuousAt f W) M) : ContinuousAt (fun W => fn (M W)) W :=
  ((polyClosed_continuousAt W).ip h h).sqrt

namespace Approach

theorem kap_cont (H : Approach X Y C ι W Ws ε) :
    PolyClosed.Mat (fun f => ContinuousAt f Ws) (kapW X C ι) := kapW_continuousAt H.dom

theorem ev_dom (H : Approach X Y C ι W Ws ε) : ∀ᶠ t in atTop, W t ∈ frameDom X C ι :=
  H.lim.eventually ((isOpen_frameDom C ι).mem_nhds H.dom)

theorem entry_lim (H : Approach X Y C ι W Ws ε) {a b : Type*}
    {M : Point (nPar d (L + 1)) → Matrix a b ℝ} (h : PolyClosed.Mat (fun f => ContinuousAt f Ws) M)
    (i : a) (j : b) : Tendsto (fun t => M (W t) i j) atTop (𝓝 (M Ws i j)) :=
  (h i j).tendsto.comp H.lim

theorem fn_lim (H : Approach X Y C ι W Ws ε) {a b : Type*} [Fintype a] [Fintype b]
    {M : Point (nPar d (L + 1)) → Matrix a b ℝ} (h : PolyClosed.Mat (fun f => ContinuousAt f Ws) M) :
    Tendsto (fun t => fn (M (W t))) atTop (𝓝 (fn (M Ws))) :=
  (continuousAt_fn h).tendsto.comp H.lim

/-- All frame matrices stay bounded along the curve. -/
theorem exists_bound (H : Approach X Y C ι W Ws ε) {a b : Type*} [Fintype a] [Fintype b]
    {M : Point (nPar d (L + 1)) → Matrix a b ℝ} (h : PolyClosed.Mat (fun f => ContinuousAt f Ws) M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop, (∀ i ≤ L + 1,
      fn (prj X (L + 1) (fac (W t)) (kapW X C ι (W t)) i) ≤ K ∧
      fn (rpre X (L + 1) (fac (W t)) (kapW X C ι (W t)) i) ≤ K ∧
      fn (rsuf X (L + 1) (fac (W t)) (kapW X C ι (W t)) i) ≤ K) ∧ fn (M (W t)) ≤ K := by
  have hP := polyClosed_continuousAt Ws
  let bd : Point (nPar d (L + 1)) → ℝ := fun V => (∑ i ∈ Finset.range (L + 2),
    (fn (prj X (L + 1) (fac V) (kapW X C ι V) i) + fn (rpre X (L + 1) (fac V) (kapW X C ι V) i) +
      fn (rsuf X (L + 1) (fac V) (kapW X C ι V) i))) + fn (M V)
  have h1 : Tendsto (fun t => bd (W t)) atTop (𝓝 (bd Ws)) :=
    (tendsto_finsetSum _ fun i _ => ((H.fn_lim (hP.mat_prj H.kap_cont i)).add
      (H.fn_lim (hP.mat_rpre H.kap_cont i))).add (H.fn_lim (hP.mat_rsuf H.kap_cont i))).add (H.fn_lim h)
  have hbd : ∀ V, 0 ≤ bd V := fun V => add_nonneg (Finset.sum_nonneg fun i _ =>
    add_nonneg (add_nonneg (fn_nonneg _) (fn_nonneg _)) (fn_nonneg _)) (fn_nonneg _)
  refine ⟨bd Ws + 1, by linarith [hbd Ws], ?_⟩
  filter_upwards [h1.eventually_lt_const (lt_add_one _)] with t ht
  have h2 : ∀ i ≤ L + 1, fn (prj X (L + 1) (fac (W t)) (kapW X C ι (W t)) i) +
      fn (rpre X (L + 1) (fac (W t)) (kapW X C ι (W t)) i) +
      fn (rsuf X (L + 1) (fac (W t)) (kapW X C ι (W t)) i) + fn (M (W t)) ≤ bd (W t) := fun i hi =>
    add_le_add (Finset.single_le_sum (f := fun i => fn (prj X (L + 1) (fac (W t)) (kapW X C ι (W t)) i) +
      fn (rpre X (L + 1) (fac (W t)) (kapW X C ι (W t)) i) +
      fn (rsuf X (L + 1) (fac (W t)) (kapW X C ι (W t)) i))
      (fun i _ => add_nonneg (add_nonneg (fn_nonneg _) (fn_nonneg _)) (fn_nonneg _))
      (Finset.mem_range.2 (by omega))) le_rfl
  refine ⟨fun i hi => ?_, ?_⟩
  · have := h2 i hi
    have e1 := fn_nonneg (prj X (L + 1) (fac (W t)) (kapW X C ι (W t)) i)
    have e2 := fn_nonneg (rpre X (L + 1) (fac (W t)) (kapW X C ι (W t)) i)
    have e3 := fn_nonneg (rsuf X (L + 1) (fac (W t)) (kapW X C ι (W t)) i)
    have e4 := fn_nonneg (M (W t))
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have := h2 0 (Nat.zero_le _)
    have e1 := fn_nonneg (prj X (L + 1) (fac (W t)) (kapW X C ι (W t)) 0)
    have e2 := fn_nonneg (rpre X (L + 1) (fac (W t)) (kapW X C ι (W t)) 0)
    have e3 := fn_nonneg (rsuf X (L + 1) (fac (W t)) (kapW X C ι (W t)) 0)
    linarith

theorem theta_lim (H : Approach X Y C ι W Ws ε) :
    Tendsto (fun t => fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 L)) atTop (𝓝 0) := by
  have := H.fn_lim ((polyClosed_continuousAt Ws).mat_rseg (X := X) H.kap_cont 1 L)
  rwa [H.interior, fn_zero] at this

theorem exists_sign (z : ℝ) : ∃ τ : ℝ, |τ| = 1 ∧ τ * z = |z| := by
  rcases le_total 0 z with h | h
  · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg h]⟩
  · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩

/-- Prefix side: `gg k ≠ 0` at the limit implies `(1+t) |Θ_k|² → 0`. -/
theorem upper (H : Approach X Y C ι W Ws ε) {k : ℕ} (hk : k < L)
    (hg : gg X (L + 1) Y (fac Ws) (kapW X C ι Ws) k ≠ 0) :
    Tendsto (fun t => (1 + t) * fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) (k + 1) L) ^ 2)
      atTop (𝓝 0) := by
  have hP := polyClosed_continuousAt Ws
  obtain ⟨s, a, hsa⟩ : ∃ s a, gg X (L + 1) Y (fac Ws) (kapW X C ι Ws) k s a ≠ 0 := by
    by_contra h; push Not at h; exact hg (by ext s a; exact h s a)
  have hm := hP.mat_rseg (X := X) (N := L + 1) H.kap_cont (k + 1) L
  obtain ⟨K, hK0, hK⟩ := H.exists_bound hm
  refine absorb (m := fun t => rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) (k + 1) L)
    (g := fun t => gg X (L + 1) Y (fac (W t)) (kapW X C ι (W t)) k s a) (K := K)
    (θ₀ := fun t => fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 L))
    ?_ H.eps_nonneg H.eps_lim H.theta_lim (fun t => fn_nonneg _) (hK.mono fun t h => h.2)
    (H.entry_lim (hP.mat_gg (Y := Y) H.kap_cont k) s a) hsa (fun t => fn_le_sum _) fun M hM => ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht using by linarith
  filter_upwards [H.low, H.ev_dom, hK, eventually_ge_atTop 0] with t hlow hdom hb ht y x
  have hκ := kapW_idem hdom
  obtain ⟨τ, hτ, hτz⟩ := exists_sign (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) (k + 1) L y x *
    gg X (L + 1) Y (fac (W t)) (kapW X C ι (W t)) k s a)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) (k + 1) L) := ⟨_, rfl⟩
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀, θ₀ = fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 L) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := hθ ▸ fn_nonneg _
  have hL := H.depth
  have b1 : fn (rpre X (L + 1) (fac (W t)) (kapW X C ι (W t)) L) ≤ θ₀ * K := by
    rw [← rseg_mul_rpre hκ hL (Nat.le_succ L)]
    exact fn_mul_le_of_le hθ₀.ge (hb.1 1 (by omega)).2.1
  have b2 : fn (rsuf X (L + 1) (fac (W t)) (kapW X C ι (W t)) (k + 1)) ≤ K * θ := by
    rw [← rsuf_mul_rseg hκ (Nat.succ_le_of_lt hk) (Nat.le_succ L)]
    exact fn_mul_le_of_le (hb.1 L (by omega)).2.2 hθ.ge
  have hmul : ∀ {u v u' v' : ℝ}, 0 ≤ u → 0 ≤ v' → u ≤ u' → v ≤ v' → u * v ≤ u' * v' :=
    fun h1 h2 h3 h4 => (mul_le_mul_of_nonneg_left h4 h1).trans (mul_le_mul_of_nonneg_right h3 h2)
  have hθ₀0 : 0 ≤ θ₀ := hθ₀ ▸ fn_nonneg _
  have key := pair_ineq (Y := Y) hκ (by linarith : 0 ≤ 1 + t) (H.eps_nonneg t) hlow
    (fun i hi => (hb.1 i hi).1) hk (Nat.lt_succ_self L) (Nat.le_succ L) a y x s (τ * (M * θ)) 1
    (α := K * (θ₀ * K)) (α' := K * θ * K) (ω := K * (θ₀ * K)) (β := K * θ * K)
    (hmul (fn_nonneg _) (by positivity) (hb.1 _ le_rfl).2.2 b1)
    (hmul (fn_nonneg _) hK0 b2 (hb.1 k (by omega)).2.1)
    (hmul (fn_nonneg _) (by positivity) (hb.1 L (by omega)).2.2 b1)
    (hmul (mul_nonneg (fn_nonneg _) (fn_nonneg _)) hK0
      (hmul (fn_nonneg _) hθ0 (hb.1 _ le_rfl).2.2 hθ.ge) (hb.1 k (by omega)).2.1)
  rw [coef_gg] at key
  have hMθ : |τ * (M * θ)| = M * θ := by rw [abs_mul, hτ, one_mul, abs_of_nonneg (mul_nonneg hM hθ0)]
  have hMθ1 : |τ * (M * θ) * 1| = M * θ := by rw [mul_one, hMθ]
  rw [hMθ, hMθ1, abs_one] at key
  have e1 : 2 * (1 + t) * (τ * (M * θ) * 1) * (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) (k + 1) L y x *
      gg X (L + 1) Y (fac (W t)) (kapW X C ι (W t)) k s a) = 2 * (1 + t) * (M * θ) *
      (|rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) (k + 1) L y x| *
        |gg X (L + 1) Y (fac (W t)) (kapW X C ι (W t)) k s a|) := by
    rw [← abs_mul, ← hτz]; ring
  rw [e1] at key
  show 2 * (1 + t) * (M * fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) (k + 1) L)) * _ ≤ (1 + t) *
    (K ^ 4 * fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) (k + 1) L) ^ 2 * ((M *
      fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 L) + 1) ^ 2 + 2 * M *
        fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 L))) + ε t * (K ^ 4 * (M *
          fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) (k + 1) L) + 1) ^ 2)
  rw [← hθ, ← hθ₀]
  refine key.trans (le_of_eq ?_)
  ring

/-- Suffix side: `ff (l+1) ≠ 0` at the limit implies `(1+t) |Ξ_l|² → 0`. -/
theorem lower (H : Approach X Y C ι W Ws ε) {l : ℕ} (hl1 : 1 ≤ l) (hl : l ≤ L)
    (hf : ff X (L + 1) Y (fac Ws) (kapW X C ι Ws) (l + 1) ≠ 0) :
    Tendsto (fun t => (1 + t) * fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 l) ^ 2)
      atTop (𝓝 0) := by
  have hP := polyClosed_continuousAt Ws
  obtain ⟨a, s, hsa⟩ : ∃ a s, ff X (L + 1) Y (fac Ws) (kapW X C ι Ws) (l + 1) a s ≠ 0 := by
    by_contra h; push Not at h; exact hf (by ext s a; exact h s a)
  have hm := hP.mat_rseg (X := X) (N := L + 1) H.kap_cont 1 l
  obtain ⟨K, hK0, hK⟩ := H.exists_bound hm
  refine absorb (m := fun t => rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 l)
    (g := fun t => ff X (L + 1) Y (fac (W t)) (kapW X C ι (W t)) (l + 1) a s) (K := K)
    (θ₀ := fun t => fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 L))
    ?_ H.eps_nonneg H.eps_lim H.theta_lim (fun t => fn_nonneg _) (hK.mono fun t h => h.2)
    (H.entry_lim (hP.mat_ff (Y := Y) H.kap_cont (l + 1)) a s) hsa (fun t => fn_le_sum _) fun M hM => ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht using by linarith
  filter_upwards [H.low, H.ev_dom, hK, eventually_ge_atTop 0] with t hlow hdom hb ht y x
  have hκ := kapW_idem hdom
  obtain ⟨τ, hτ, hτz⟩ := exists_sign (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 l y x *
    ff X (L + 1) Y (fac (W t)) (kapW X C ι (W t)) (l + 1) a s)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 l) := ⟨_, rfl⟩
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀, θ₀ = fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 L) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := hθ ▸ fn_nonneg _
  have hL := H.depth
  have b1 : fn (rpre X (L + 1) (fac (W t)) (kapW X C ι (W t)) l) ≤ θ * K := by
    rw [← rseg_mul_rpre hκ hl1 (by omega : l ≤ L + 1)]
    exact fn_mul_le_of_le hθ.ge (hb.1 1 (by omega)).2.1
  have b2 : fn (rsuf X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1) ≤ K * θ₀ := by
    rw [← rsuf_mul_rseg hκ hL (Nat.le_succ L)]
    exact fn_mul_le_of_le (hb.1 L (by omega)).2.2 hθ₀.ge
  have hmul : ∀ {u v u' v' : ℝ}, 0 ≤ u → 0 ≤ v' → u ≤ u' → v ≤ v' → u * v ≤ u' * v' :=
    fun h1 h2 h3 h4 => (mul_le_mul_of_nonneg_left h4 h1).trans (mul_le_mul_of_nonneg_right h3 h2)
  have hθ₀0 : 0 ≤ θ₀ := hθ₀ ▸ fn_nonneg _
  have key := pair_ineq (Y := Y) hκ (by linarith : 0 ≤ 1 + t) (H.eps_nonneg t) hlow
    (fun i hi => (hb.1 i hi).1) (by omega : 0 < l) (by omega : l < L + 1) (by omega : 1 ≤ L + 1) a y x s
    1 (τ * (M * θ))
    (α := K * (θ * K)) (α' := K * θ₀ * K) (ω := K * θ₀ * K) (β := K * θ * K)
    (hmul (fn_nonneg _) (by positivity) (hb.1 _ (by omega)).2.2 b1)
    (hmul (fn_nonneg _) hK0 b2 (hb.1 0 (by omega)).2.1)
    (hmul (fn_nonneg _) hK0 b2 (hb.1 1 (by omega)).2.1)
    (hmul (mul_nonneg (fn_nonneg _) (fn_nonneg _)) hK0
      (hmul (fn_nonneg _) hθ0 (hb.1 _ (by omega)).2.2 hθ.ge) (hb.1 0 (by omega)).2.1)
  rw [coef_ff] at key
  have hMθ : |τ * (M * θ)| = M * θ := by rw [abs_mul, hτ, one_mul, abs_of_nonneg (mul_nonneg hM hθ0)]
  have hMθ1 : |1 * (τ * (M * θ))| = M * θ := by rw [one_mul, hMθ]
  rw [hMθ, hMθ1, abs_one] at key
  have e1 : 2 * (1 + t) * (1 * (τ * (M * θ))) * (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) (0 + 1) l y x *
      ff X (L + 1) Y (fac (W t)) (kapW X C ι (W t)) (l + 1) a s) = 2 * (1 + t) * (M * θ) *
      (|rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 l y x| *
        |ff X (L + 1) Y (fac (W t)) (kapW X C ι (W t)) (l + 1) a s|) := by
    rw [← abs_mul, ← hτz]; ring
  rw [e1] at key
  show 2 * (1 + t) * (M * fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 l)) * _ ≤ (1 + t) *
    (K ^ 4 * fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 l) ^ 2 * ((M *
      fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 L) + 1) ^ 2 + 2 * M *
        fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 L))) + ε t * (K ^ 4 * (M *
          fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 l) + 1) ^ 2)
  rw [← hθ, ← hθ₀]
  refine key.trans (le_of_eq ?_)
  ring

end Approach

end LinearFlow
