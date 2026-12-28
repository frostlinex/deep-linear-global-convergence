module

public import LinearFlow.Statement
public import LinearFlow.Pairs.Horizon

/-!
# `k₊` and the neutral subspace in terms of the limits `A^*`, `R_*`

`kPlus`, `zeroIdx` and `neutralSubspace` are defined from the trajectory alone. Here they are
computed from the spectral data of Section 4.1. In particular the neutral subspace is
`R_{*,0}(ker A_0^*)` and has dimension `k₀`.
-/

@[expose] public section


open Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {n m : ℕ} {F : Point n → ℝ} {O : Set (Point n)} {x : ℝ → Point n}

theorem scaledHessian_eq (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x) {s : ℝ} (hs : 0 ≤ s) :
    scaledHessian F x (Real.exp s - 1) = Jop F (state x s) := by
  ext1 v
  rw [Jop_apply hF (hx.logTime_mem hs)]
  simp [scaledHessian, state, logTime]

theorem lam_eq (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x) (a : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    lam F x a (Real.exp s - 1) = eigOf F a (state x s) := by
  rw [lam, scaledHessian_eq hF hx hs]; rfl

theorem tendsto_log_one_add : Tendsto (fun t : ℝ => Real.log (1 + t)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)

/-- Limits in `t` and in `s = log(1+t)` agree. -/
theorem tendsto_time_iff {α : Type*} {g h : ℝ → α} {l : Filter α}
    (he : ∀ s ≥ 0, g (Real.exp s - 1) = h s) : Tendsto g atTop l ↔ Tendsto h atTop l := by
  constructor
  · intro hg
    refine (hg.comp tendsto_exp_sub_one).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with s hs using he s hs
  · intro hh
    refine (hh.comp tendsto_log_one_add).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h1 := he (Real.log (1 + t)) (Real.log_nonneg (by linarith))
    rw [Real.exp_log (by linarith), add_sub_cancel_left] at h1
    exact h1.symm

/-- The spectral data of Section 4.1 for the trajectory `x`, with the scales of the state. -/
abbrev TailOf (F : Point n → ℝ) (x : ℝ → Point n) (m : ℕ) (blk : Fin n → ℕ) (c : ℕ → Fin n)
    (R : Fin n → ℝ → Point n) (Rs : Fin n → Point n) (As : Fin n → ℝ) : Prop :=
  SpectralTail n m (fun j s => spaceDeriv F j (state x s)) (fun s => Jop F (state x s))
    R (fun a s => eigOf F a (state x s)) blk (fun i s => scaleOf F c i (state x s)) Rs As

variable {blk : Fin n → ℕ} {c : ℕ → Fin n} {R : Fin n → ℝ → Point n} {Rs : Fin n → Point n}
  {As : Fin n → ℝ}

/-- The three kinds of eigenvalues. -/
theorem eig_limit (H : TailOf F x m blk c R Rs As)
    (hinf : ∀ i ≤ m, i ≠ 0 → Tendsto (fun s => scaleOf F c i (state x s)) atTop atTop) (a : Fin n) :
    (blk a = 0 ∧ Tendsto (fun s => eigOf F a (state x s)) atTop (𝓝 (As a))) ∨
    (blk a ≠ 0 ∧ 0 < As a ∧ Tendsto (fun s => eigOf F a (state x s)) atTop atTop) ∨
    (blk a ≠ 0 ∧ As a < 0 ∧ Tendsto (fun s => eigOf F a (state x s)) atTop atBot) := by
  by_cases h0 : blk a = 0
  · left
    refine ⟨h0, ?_⟩
    have := H.lam_lim a
    simpa [h0, scaleOf_zero] using this
  · right
    have h1 := hinf (blk a) (H.blk_le a) h0
    have h2 : (fun s => eigOf F a (state x s) / scaleOf F c (blk a) (state x s) *
        scaleOf F c (blk a) (state x s)) =ᶠ[atTop] fun s => eigOf F a (state x s) := by
      filter_upwards [h1.eventually_gt_atTop 0] with s hs
      field_simp
    rcases lt_or_gt_of_ne (H.As_ne a h0) with hA | hA
    · exact Or.inr ⟨h0, hA, ((H.lam_lim a).neg_mul_atTop hA h1).congr' h2⟩
    · exact Or.inl ⟨h0, hA, ((H.lam_lim a).pos_mul_atTop hA h1).congr' h2⟩

/-- `k₊` is the number of positive entries of `A_0^*, …, A_m^*`. -/
theorem kPlus_eq (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x) (H : TailOf F x m blk c R Rs As)
    (hinf : ∀ i ≤ m, i ≠ 0 → Tendsto (fun s => scaleOf F c i (state x s)) atTop atTop) :
    kPlus F x = Fintype.card {a : Fin n // 0 < As a} := by
  classical
  have h1 : {a : Fin n | ∃ L : EReal, 0 < L ∧ Tendsto (fun t => (lam F x a t : EReal)) atTop (𝓝 L)} =
      {a | 0 < As a} := by
    ext a
    have h2 : ∀ L : EReal, Tendsto (fun t => (lam F x a t : EReal)) atTop (𝓝 L) ↔
        Tendsto (fun s => (eigOf F a (state x s) : EReal)) atTop (𝓝 L) := fun L =>
      tendsto_time_iff fun s hs => by rw [lam_eq hF hx a hs]
    simp only [mem_ofPred_eq, h2]
    rcases eig_limit H hinf a with ⟨-, h⟩ | ⟨-, hA, h⟩ | ⟨-, hA, h⟩
    · constructor
      · rintro ⟨L, hL, hLt⟩
        have := tendsto_nhds_unique hLt (EReal.tendsto_coe.2 h)
        rw [this] at hL; exact_mod_cast hL
      · exact fun hA => ⟨(As a : EReal), by exact_mod_cast hA, EReal.tendsto_coe.2 h⟩
    · exact ⟨fun _ => hA, fun _ => ⟨⊤, EReal.zero_lt_top, EReal.tendsto_coe_nhds_top_iff.2 h⟩⟩
    · constructor
      · rintro ⟨L, hL, hLt⟩
        have := tendsto_nhds_unique hLt (EReal.tendsto_coe_nhds_bot_iff.2 h)
        rw [this] at hL; exact absurd hL (by simp)
      · exact fun h' => absurd h' (not_lt.2 hA.le)
  rw [kPlus, h1, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rfl

/-- The eigenvalues with limit `0` are the zero entries of `A_0^*`. -/
theorem zeroIdx_eq (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x) (H : TailOf F x m blk c R Rs As)
    (hinf : ∀ i ≤ m, i ≠ 0 → Tendsto (fun s => scaleOf F c i (state x s)) atTop atTop) :
    zeroIdx F x = kerSet blk As := by
  ext a
  have h2 : Tendsto (lam F x a) atTop (𝓝 0) ↔ Tendsto (fun s => eigOf F a (state x s)) atTop (𝓝 0) :=
    tendsto_time_iff fun s hs => lam_eq hF hx a hs
  show Tendsto (lam F x a) atTop (𝓝 0) ↔ blk a = 0 ∧ As a = 0
  rw [h2]
  rcases eig_limit H hinf a with ⟨h0, h⟩ | ⟨h0, -, h⟩ | ⟨h0, -, h⟩
  · exact ⟨fun h' => ⟨h0, tendsto_nhds_unique h h'⟩, fun h' => h'.2 ▸ h⟩
  · exact ⟨fun h' => absurd h' (not_tendsto_nhds_of_tendsto_atTop h 0), fun h' => absurd h'.1 h0⟩
  · exact ⟨fun h' => absurd h' (not_tendsto_nhds_of_tendsto_atBot h 0), fun h' => absurd h'.1 h0⟩

/-- **The neutral subspace** is spanned by the limits of the eigenvectors that belong to the
zero entries of `A_0^*`: `𝒩 = R_{*,0}(ker A_0^*)`. -/
theorem neutralSubspace_eq (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x)
    (H : TailOf F x m blk c R Rs As)
    (hinf : ∀ i ≤ m, i ≠ 0 → Tendsto (fun s => scaleOf F c i (state x s)) atTop atTop) :
    neutralSubspace F x = Submodule.span ℝ (Rs '' kerSet blk As) := by
  classical
  have hz := zeroIdx_eq hF hx H hinf
  apply le_antisymm
  · rintro v ⟨w, hw, hlim⟩
    -- `v` is orthogonal to the other limit vectors
    have horth : ∀ b ∉ kerSet blk As, ⟪Rs b, v⟫ = 0 := by
      intro b hb
      -- eigenvalues with another limit are eventually different
      have hsep : ∀ᶠ s in atTop, ∀ a ∈ kerSet blk As, eigOf F b (state x s) ≠ eigOf F a (state x s) := by
        have h1 : ∀ a : Fin n, ∀ᶠ s in atTop, a ∈ kerSet blk As →
            eigOf F b (state x s) ≠ eigOf F a (state x s) := by
          intro a
          by_cases ha : a ∈ kerSet blk As
          · have ha0 : Tendsto (fun s => eigOf F a (state x s)) atTop (𝓝 0) := by
              rcases eig_limit H hinf a with ⟨-, h⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
              · rwa [ha.2] at h
              · exact absurd ha.1 h0
              · exact absurd ha.1 h0
            have h2 : ∀ᶠ s in atTop, eigOf F b (state x s) ≠ eigOf F a (state x s) := by
              rcases eig_limit H hinf b with ⟨h0, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
              · have hne : As b ≠ 0 := fun h' => hb ⟨h0, h'⟩
                have h3 := (h.sub ha0).eventually_ne (by simpa using hne)
                filter_upwards [h3] with s hs heq using hs (by rw [heq, sub_self])
              · filter_upwards [h.eventually_gt_atTop 1, ha0.eventually_lt_const one_pos] with s h3 h4 heq
                linarith
              · filter_upwards [h.eventually_lt_atBot (-1),
                  ha0.eventually_const_lt (show (-1:ℝ) < 0 by norm_num)] with s h3 h4 heq
                linarith
            filter_upwards [h2] with s hs _ using hs
          · exact Eventually.of_forall fun s h => absurd h ha
        filter_upwards [eventually_all.2 h1] with s hs a ha using hs a ha
      have h2 : ∀ᶠ s in atTop, ⟪R b s, w (Real.exp s - 1)⟫ = 0 := by
        filter_upwards [hsep, tendsto_exp_sub_one.eventually hw, eventually_ge_atTop 0, H.eig]
          with s h3 h4 h5 h6
        have hsymm := Jop_symmetric hF (p := state x s) (hx.logTime_mem h5)
        refine Submodule.span_induction (p := fun u _ => ⟪R b s, u⟫ = 0) ?_ ?_ ?_ ?_ h4
        · rintro u ⟨a, ha, hu⟩
          rw [scaledHessian_eq hF hx h5, lam_eq hF hx a h5] at hu
          have h7 : ⟪Jop F (state x s) (R b s), u⟫ = ⟪R b s, Jop F (state x s) u⟫ := hsymm _ _
          rw [h6 b, hu, inner_smul_left, inner_smul_right] at h7
          have h8 : (eigOf F b (state x s) - eigOf F a (state x s)) * ⟪R b s, u⟫ = 0 := by
            have : eigOf F b (state x s) * ⟪R b s, u⟫ = eigOf F a (state x s) * ⟪R b s, u⟫ := by
              simpa using h7
            linarith
          rcases mul_eq_zero.1 h8 with h9 | h9
          · exact absurd (sub_eq_zero.1 h9) (h3 a (hz ▸ ha))
          · exact h9
        · exact inner_zero_right _
        · intro u u' _ _ h h'; rw [inner_add_right, h, h', add_zero]
        · intro r u _ h; rw [inner_smul_right, h, mul_zero]
      have h3 : Tendsto (fun s => ⟪R b s, w (Real.exp s - 1)⟫) atTop (𝓝 ⟪Rs b, v⟫) :=
        (H.R_lim b).inner (hlim.comp tendsto_exp_sub_one)
      exact tendsto_nhds_unique h3 (tendsto_const_nhds.congr' (EventuallyEq.symm h2))
    rw [frame_expand H.Rs_orth v]
    refine Submodule.sum_mem _ fun b _ => ?_
    by_cases hb : b ∈ kerSet blk As
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _ hb))
    · rw [horth b hb, zero_smul]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨fun t => R a (Real.log (1 + t)), ?_, (H.R_lim a).comp tendsto_log_one_add⟩
    filter_upwards [tendsto_log_one_add.eventually H.eig, eventually_ge_atTop 0] with t h1 h2
    refine Submodule.subset_span ⟨a, hz ▸ ha, ?_⟩
    have h3 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    have h4 : Real.exp (Real.log (1 + t)) - 1 = t := by rw [Real.exp_log (by linarith)]; ring
    have h5 := scaledHessian_eq hF hx h3
    have h6 := lam_eq hF hx a h3
    rw [h4] at h5 h6
    rw [h5, h6]; exact h1 a

/-- The neutral subspace has dimension `k₀`. -/
theorem finrank_neutralSubspace (hF : AnalyticOnNhd ℝ F O) (hx : IsFlowLine F O x)
    (H : TailOf F x m blk c R Rs As)
    (hinf : ∀ i ≤ m, i ≠ 0 → Tendsto (fun s => scaleOf F c i (state x s)) atTop atTop) :
    Module.finrank ℝ (neutralSubspace F x) = (zeroIdx F x).ncard := by
  classical
  rw [neutralSubspace_eq hF hx H hinf, zeroIdx_eq hF hx H hinf]
  have h1 : LinearIndependent ℝ fun a : kerSet blk As => Rs a :=
    H.Rs_orth.linearIndependent.comp _ Subtype.val_injective
  have h2 : Rs '' kerSet blk As = Set.range fun a : kerSet blk As => Rs a := by
    ext v; simp
  rw [h2, finrank_span_eq_card h1, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

end LinearFlow
