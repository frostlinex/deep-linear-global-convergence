module

public import LinearFlow.Network.Neutral

/-!
# The endpoint condition for the network (Lemma 9.3)
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ} {N L p r : ℕ}

theorem hessian_loss_one {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d N)) (Fin p) ℝ}
    (W : Point (nPar d N)) {l : ℕ} (hl : l < N) (M : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) :
    ⟪fderiv ℝ (gradient (loss X Y)) W (vec N (one l M)), vec N (one l M)⟫ =
      fn (suf N (fac W) (l + 1) * M * pre X (fac W) l) ^ 2 := by
  have h := (deriv_of_quartic (analytic_loss (X := X) (Y := Y)) (W := W) (ξ := vec N (one l M))
    (c₀ := 1 / 2 * ip (pre X (fac W) N - Y) (pre X (fac W) N - Y))
    (c₁ := ip (pre X (fac W) N - Y) (suf N (fac W) (l + 1) * M * pre X (fac W) l))
    (c₂ := 1 / 2 * ip (suf N (fac W) (l + 1) * M * pre X (fac W) l)
      (suf N (fac W) (l + 1) * M * pre X (fac W) l)) (c₃ := 0) (c₄ := 0) fun a => by
      rw [loss, pre_line_one W hl, show pre X (fac W) N + a • (suf N (fac W) (l + 1) * M *
        pre X (fac W) l) - Y = (pre X (fac W) N - Y) + a • (suf N (fac W) (l + 1) * M *
          pre X (fac W) l) + a ^ 2 • 0 by rw [smul_zero]; abel]
      rw [ip_expand]; simp only [ip_zero_right]; ring).2
  rw [h, fn_sq]; ring

/-- The Hessian in a frame direction. -/
theorem hessian_frameDir {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d N)) (Fin p) ℝ}
    {C : Matrix (Fin r) (Fin (d N)) ℝ} {ι : Matrix (Fin p) (Fin r) ℝ}
    (W : Point (nPar d N)) {l : ℕ} (hl : l < N) (B : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) :
    ⟪fderiv ℝ (gradient (loss X Y)) W (frameDir X C ι l B W), frameDir X C ι l B W⟫ =
      fn (rsuf X N (fac W) (kapW X C ι W) (l + 1) * B * rpre X N (fac W) (kapW X C ι W) l) ^ 2 := by
  rw [frameDir, hessian_loss_one W hl, rsuf, rpre]
  simp only [Matrix.mul_assoc]

theorem vec_one_sub (l : ℕ) (M M' : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) :
    vec N (one l M) - vec N (one l M') = vec N (one l (M - M')) := by
  have h : one l M = (one l (M - M') + one l M' : Chain d) := by rw [← one_add, sub_add_cancel]
  rw [h, vec_add, add_sub_cancel_right]

variable {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d (L + 1))) (Fin p) ℝ}
  {C : Matrix (Fin r) (Fin (d (L + 1))) ℝ} {ι : Matrix (Fin p) (Fin r) ℝ}
  {W : ℝ → Point (nPar d (L + 1))} {Ws : Point (nPar d (L + 1))} {ε : ℝ → ℝ}

namespace Approach

theorem frameDir_lim (H : Approach X Y C ι W Ws ε) {l : ℕ} (hl : l < L + 1)
    (B : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) :
    Tendsto (fun t => frameDir X C ι l B (W t)) atTop (𝓝 (frameDir X C ι l B Ws)) := by
  have hP := polyClosed_continuousAt Ws
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hM : PolyClosed.Mat (fun f => ContinuousAt f Ws) fun V =>
      prj X (L + 1) (fac V) (kapW X C ι V) (l + 1) * B * prj X (L + 1) (fac V) (kapW X C ι V) l -
        prj X (L + 1) (fac Ws) (kapW X C ι Ws) (l + 1) * B * prj X (L + 1) (fac Ws) (kapW X C ι Ws) l :=
    hP.mat_sub (hP.mat_mul (hP.mat_mul (hP.mat_prj H.kap_cont _) (hP.mat_const B)) (hP.mat_prj H.kap_cont _))
      (hP.mat_const _)
  have h1 := H.fn_lim hM
  rw [sub_self, fn_zero] at h1
  refine h1.congr fun t => ?_
  rw [frameDir, frameDir, vec_one_sub, norm_vec_one hl]

/-- Interior products along which `(1+t)|Θ|² → 0` vanish at the limit. -/
theorem eq_zero_of_lim (H : Approach X Y C ι W Ws ε) {k l : ℕ}
    (h : Tendsto (fun t => (1 + t) * fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) k l) ^ 2)
      atTop (𝓝 0)) : rseg X (L + 1) (fac Ws) (kapW X C ι Ws) k l = 0 := by
  have hP := polyClosed_continuousAt Ws
  refine fn_eq_zero ?_
  by_contra hne
  have h1 := H.fn_lim (hP.mat_rseg (X := X) (N := L + 1) H.kap_cont k l)
  have h2 : Tendsto (fun t : ℝ => 1 + t) atTop atTop := tendsto_atTop_add_const_left _ 1 tendsto_id
  have hpos : 0 < fn (rseg X (L + 1) (fac Ws) (kapW X C ι Ws) k l) ^ 2 := by
    have := fn_nonneg (rseg X (L + 1) (fac Ws) (kapW X C ι Ws) k l)
    positivity
  exact not_tendsto_nhds_of_tendsto_atTop (h2.atTop_mul_pos hpos (h1.pow 2)) 0 h

theorem upper_dir (H : Approach X Y C ι W Ws ε) {k : ℕ} (hk : k < L)
    (hg : gg X (L + 1) Y (fac Ws) (kapW X C ι Ws) k ≠ 0) (B : Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) :
    Tendsto (fun t => (1 + t) * ⟪fderiv ℝ (gradient (loss X Y)) (W t) (frameDir X C ι k B (W t)),
      frameDir X C ι k B (W t)⟫) atTop (𝓝 0) := by
  have hP := polyClosed_continuousAt Ws
  obtain ⟨K, hK0, hK⟩ := H.exists_bound (hP.mat_rseg (X := X) (N := L + 1) H.kap_cont (k + 1) L)
  refine squeeze_zero' ?_ ?_ (by simpa using (H.upper hk hg).const_mul ((K ^ 2 * fn B) ^ 2))
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hessian_frameDir _ (by omega)]; positivity
  filter_upwards [H.ev_dom, hK, eventually_ge_atTop 0] with t hdom hb ht
  have hκ := kapW_idem hdom
  rw [hessian_frameDir _ (by omega)]
  have b1 : fn (rsuf X (L + 1) (fac (W t)) (kapW X C ι (W t)) (k + 1) * B *
      rpre X (L + 1) (fac (W t)) (kapW X C ι (W t)) k) ≤
      K * fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) (k + 1) L) * fn B * K := by
    refine fn_mul_le_of_le (fn_mul_le_of_le ?_ le_rfl) (hb.1 k (by omega)).2.1
    rw [← rsuf_mul_rseg hκ (Nat.succ_le_of_lt hk) (Nat.le_succ L)]
    exact fn_mul_le_of_le (hb.1 L (by omega)).2.2 le_rfl
  calc (1 + t) * fn (rsuf X (L + 1) (fac (W t)) (kapW X C ι (W t)) (k + 1) * B *
        rpre X (L + 1) (fac (W t)) (kapW X C ι (W t)) k) ^ 2
      ≤ (1 + t) * (K * fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) (k + 1) L) * fn B * K) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fn_nonneg _) b1 2) (by linarith)
    _ = _ := by ring

theorem lower_dir (H : Approach X Y C ι W Ws ε) {l : ℕ} (hl1 : 1 ≤ l) (hl : l ≤ L)
    (hf : ff X (L + 1) Y (fac Ws) (kapW X C ι Ws) (l + 1) ≠ 0)
    (B : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) :
    Tendsto (fun t => (1 + t) * ⟪fderiv ℝ (gradient (loss X Y)) (W t) (frameDir X C ι l B (W t)),
      frameDir X C ι l B (W t)⟫) atTop (𝓝 0) := by
  have hP := polyClosed_continuousAt Ws
  obtain ⟨K, hK0, hK⟩ := H.exists_bound (hP.mat_rseg (X := X) (N := L + 1) H.kap_cont 1 l)
  refine squeeze_zero' ?_ ?_ (by simpa using (H.lower hl1 hl hf).const_mul ((K ^ 2 * fn B) ^ 2))
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hessian_frameDir _ (by omega)]; positivity
  filter_upwards [H.ev_dom, hK, eventually_ge_atTop 0] with t hdom hb ht
  have hκ := kapW_idem hdom
  rw [hessian_frameDir _ (by omega)]
  have b1 : fn (rsuf X (L + 1) (fac (W t)) (kapW X C ι (W t)) (l + 1) * B *
      rpre X (L + 1) (fac (W t)) (kapW X C ι (W t)) l) ≤
      K * fn B * (fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 l) * K) := by
    refine fn_mul_le_of_le (fn_mul_le_of_le (hb.1 _ (by omega)).2.2 le_rfl) ?_
    rw [← rseg_mul_rpre hκ hl1 (by omega : l ≤ L + 1)]
    exact fn_mul_le_of_le le_rfl (hb.1 1 (by omega)).2.1
  calc (1 + t) * fn (rsuf X (L + 1) (fac (W t)) (kapW X C ι (W t)) (l + 1) * B *
        rpre X (L + 1) (fac (W t)) (kapW X C ι (W t)) l) ^ 2
      ≤ (1 + t) * (K * fn B * (fn (rseg X (L + 1) (fac (W t)) (kapW X C ι (W t)) 1 l) * K)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fn_nonneg _) b1 2) (by linarith)
    _ = _ := by ring

end Approach

theorem exists_ne_entry {a b : Type*} {M : Matrix a b ℝ} (h : M ≠ 0) : ∃ i j, M i j ≠ 0 := by
  by_contra h'; push Not at h'; exact h (by ext i j; exact h' i j)

theorem entry_unit {a b c e : Type*} [Fintype b] [Fintype c] [DecidableEq b] [DecidableEq c]
    (P : Matrix a b ℝ) (G : Matrix c e ℝ) (u : a) (x : b) (s : c) (v : e) :
    (P * vecMulVec (Pi.single x (1:ℝ)) (Pi.single s (1:ℝ)) * G) u v = P u x * G s v := by
  rw [mul_vecMulVec_mul, vecMulVec_apply, mulVec_single_one, single_one_vecMul]; rfl

/-- **Lemma 9.3.** Two functions of the family vanish at the limit, with differentials that are
independent on every subspace that contains the limits of the neutral directions. -/
theorem two_functions {C : Fin r → Fin (d (L + 1)) → ℚ} {ι : Fin p → Fin r → ℚ}
    (H : Approach X Y (ratM (Matrix.of C)) (ratM (Matrix.of ι)) W Ws ε)
    (hgg : gg X (L + 1) Y (fac Ws) (kapW X (ratM (Matrix.of C)) (ratM (Matrix.of ι)) Ws) 0 ≠ 0)
    (hprj : ∀ i, 1 ≤ i → i ≤ L →
      prj X (L + 1) (fac Ws) (kapW X (ratM (Matrix.of C)) (ratM (Matrix.of ι)) Ws) i ≠ 0)
    {𝒩 : Submodule ℝ (Point (nPar d (L + 1)))}
    (h𝒩 : ∀ (ξ : ℝ → Point (nPar d (L + 1))) (ξs : Point (nPar d (L + 1))),
      Tendsto ξ atTop (𝓝 ξs) →
      Tendsto (fun t => (1 + t) * ⟪fderiv ℝ (gradient (loss X Y)) (W t) (ξ t), ξ t⟫) atTop (𝓝 0) →
      ξs ∈ 𝒩) : EndpointCondition (netFamily X Y) 2 Ws 𝒩 := by
  classical
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = kapW X (ratM (Matrix.of C)) (ratM (Matrix.of ι)) Ws := ⟨_, rfl⟩
  have hκ : κ * pre X (fac Ws) (L + 1) * κ = κ := by rw [hκdef]; exact kapW_idem H.dom
  have hL := H.depth
  -- the last prefix vanishes
  have hlast : gg X (L + 1) Y (fac Ws) κ L = 0 := by
    have h1 : rpre X (L + 1) (fac Ws) κ L = 0 := by
      rw [← rseg_mul_rpre hκ hL (Nat.le_succ L), hκdef, H.interior, Matrix.zero_mul]
    rw [gg, h1, Matrix.zero_mul, Matrix.zero_mul]
  -- the first prefix that vanishes
  obtain ⟨k, hkL, hgk, hgk1⟩ : ∃ k < L, gg X (L + 1) Y (fac Ws) κ k ≠ 0 ∧
      gg X (L + 1) Y (fac Ws) κ (k + 1) = 0 := by
    have hex : ∃ i, gg X (L + 1) Y (fac Ws) κ i = 0 := ⟨L, hlast⟩
    have h0 : Nat.find hex ≠ 0 := fun h => by
      have := Nat.find_spec hex
      rw [h, hκdef] at this; exact hgg this
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hle : Nat.find hex ≤ L := Nat.find_min' hex hlast
    refine ⟨k, by omega, Nat.find_min hex (by omega), ?_⟩
    have := Nat.find_spec hex
    rwa [hk] at this
  have hθ : rseg X (L + 1) (fac Ws) κ (k + 1) L = 0 := by
    rw [hκdef] at hgk ⊢
    exact H.eq_zero_of_lim (H.upper hkL hgk)
  have hfk : ff X (L + 1) Y (fac Ws) κ (k + 1) = 0 := by
    have h1 : rsuf X (L + 1) (fac Ws) κ (k + 1) = 0 := by
      rw [← rsuf_mul_rseg hκ (Nat.succ_le_of_lt hkL) (Nat.le_succ L), hθ, Matrix.mul_zero]
    rw [ff, h1, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  have hflast : ff X (L + 1) Y (fac Ws) κ (L + 1) ≠ 0 := by
    rw [ff_last]
    intro h
    rw [← hκdef] at hgg
    exact hgg (by rw [← Matrix.transpose_transpose (gg X (L + 1) Y (fac Ws) κ 0), h, Matrix.transpose_zero])
  -- the last suffix that vanishes
  obtain ⟨j, hkj, hjL, hfj, hfj1⟩ : ∃ j, k + 1 ≤ j ∧ j ≤ L ∧ ff X (L + 1) Y (fac Ws) κ j = 0 ∧
      ff X (L + 1) Y (fac Ws) κ (j + 1) ≠ 0 := by
    have hex : ∃ m, ff X (L + 1) Y (fac Ws) κ (k + 1 + m + 1) ≠ 0 :=
      ⟨L - (k + 1), by rwa [show k + 1 + (L - (k + 1)) + 1 = L + 1 by omega]⟩
    have hle : Nat.find hex ≤ L - (k + 1) :=
      Nat.find_min' hex (by rwa [show k + 1 + (L - (k + 1)) + 1 = L + 1 by omega])
    refine ⟨k + 1 + Nat.find hex, by omega, by omega, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0]; exact hfk
    · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      push Not at this
      rwa [show k + 1 + (Nat.find hex - 1) + 1 = k + 1 + Nat.find hex by omega] at this
  -- entries and directions
  have hpk := hprj (k + 1) (by omega) (by omega)
  have hpj := hprj j (by omega) hjL
  rw [← hκdef] at hpk hpj
  obtain ⟨u, x, hux⟩ := exists_ne_entry hpk
  obtain ⟨s, v, hsv⟩ := exists_ne_entry hgk
  obtain ⟨y, u', hyu⟩ := exists_ne_entry hpj
  obtain ⟨a, v', hav⟩ := exists_ne_entry hfj1
  let B₁ : Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ := vecMulVec (Pi.single x 1) (Pi.single s 1)
  let B₂ : Matrix (Fin (d (j + 1))) (Fin (d j)) ℝ := vecMulVec (Pi.single a 1) (Pi.single y 1)
  let h₁ := ggFun X Y (ratM (Matrix.of C)) (ratM (Matrix.of ι)) (k + 1) u v
  let h₂ := ffFun X Y (ratM (Matrix.of C)) (ratM (Matrix.of ι)) j u' v'
  let ξ₁ := frameDir X (ratM (Matrix.of C)) (ratM (Matrix.of ι)) k B₁ Ws
  let ξ₂ := frameDir X (ratM (Matrix.of C)) (ratM (Matrix.of ι)) j B₂ Ws
  have hξ₁ : ξ₁ ∈ 𝒩 := h𝒩 _ _ (H.frameDir_lim (by omega) B₁)
    (H.upper_dir hkL (by rw [← hκdef]; exact hgk) B₁)
  have hξ₂ : ξ₂ ∈ 𝒩 := h𝒩 _ _ (H.frameDir_lim (by omega) B₂)
    (H.lower_dir (by omega) hjL (by rw [← hκdef]; exact hfj1) B₂)
  have e11 : fderiv ℝ h₁.toFun Ws ξ₁ ≠ 0 := by
    have := fderiv_ggFun_succ (Y := Y) H.dom (show k < L + 1 by omega) B₁ u v
    rw [← hκdef, entry_unit] at this
    rw [show fderiv ℝ h₁.toFun Ws ξ₁ = _ from this]
    exact mul_ne_zero hux hsv
  have e12 : fderiv ℝ h₁.toFun Ws ξ₂ = 0 :=
    fderiv_ggFun_of_le H.dom (show j < L + 1 by omega) hkj B₂ u v
  have e21 : fderiv ℝ h₂.toFun Ws ξ₁ = 0 :=
    fderiv_ffFun_of_lt H.dom (show k < L + 1 by omega) (by omega) (by omega) B₁ u' v'
  have e22 : fderiv ℝ h₂.toFun Ws ξ₂ ≠ 0 := by
    have := fderiv_ffFun_self (Y := Y) H.dom (show j < L + 1 by omega) B₂ u' v'
    have ht : B₂ᵀ = vecMulVec (Pi.single y 1) (Pi.single a 1) := transpose_vecMulVec _ _
    rw [ht, ← hκdef, entry_unit] at this
    rw [show fderiv ℝ h₂.toFun Ws ξ₂ = _ from this]
    exact mul_ne_zero hyu hav
  refine ⟨![h₁, h₂], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact Or.inl ⟨r, C, ι, k + 1, u, v, rfl⟩
    · exact Or.inr ⟨r, C, ι, j, u', v', rfl⟩
  · intro i
    fin_cases i
    · refine ⟨H.dom, ?_⟩
      show gg X (L + 1) Y (fac Ws) (kapW X (ratM (Matrix.of C)) (ratM (Matrix.of ι)) Ws) (k + 1) u v = 0
      rw [← hκdef, hgk1]; rfl
    · refine ⟨H.dom, ?_⟩
      show ff X (L + 1) Y (fac Ws) (kapW X (ratM (Matrix.of C)) (ratM (Matrix.of ι)) Ws) j u' v' = 0
      rw [← hκdef, hfj]; rfl
  · have hform : (fun i : Fin 2 => ((fderiv ℝ ((![h₁, h₂] : Fin 2 → LocalFun univ) i).toFun Ws :
        Point (nPar d (L + 1)) →L[ℝ] ℝ) : Point (nPar d (L + 1)) →ₗ[ℝ] ℝ).domRestrict 𝒩) =
        ![((fderiv ℝ h₁.toFun Ws : Point (nPar d (L + 1)) →L[ℝ] ℝ) :
            Point (nPar d (L + 1)) →ₗ[ℝ] ℝ).domRestrict 𝒩,
          ((fderiv ℝ h₂.toFun Ws : Point (nPar d (L + 1)) →L[ℝ] ℝ) :
            Point (nPar d (L + 1)) →ₗ[ℝ] ℝ).domRestrict 𝒩] := by
      funext i; fin_cases i <;> rfl
    rw [hform, LinearIndependent.pair_iff]
    intro s' t' hst
    have f1 := congrArg (fun φ : 𝒩 →ₗ[ℝ] ℝ => φ ⟨ξ₁, hξ₁⟩) hst
    have f2 := congrArg (fun φ : 𝒩 →ₗ[ℝ] ℝ => φ ⟨ξ₂, hξ₂⟩) hst
    have g1 : s' * fderiv ℝ h₁.toFun Ws ξ₁ + t' * fderiv ℝ h₂.toFun Ws ξ₁ = 0 := f1
    have g2 : s' * fderiv ℝ h₁.toFun Ws ξ₂ + t' * fderiv ℝ h₂.toFun Ws ξ₂ = 0 := f2
    rw [e21, mul_zero, add_zero] at g1
    rw [e12, mul_zero, zero_add] at g2
    exact ⟨(mul_eq_zero.1 g1).resolve_right e11, (mul_eq_zero.1 g2).resolve_right e22⟩

end LinearFlow
