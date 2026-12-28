module

public import LinearFlow.Packing.ClassCover

/-!
# Section 6: the number of parts, and covers of the initial points of one class
-/

@[expose] public section


open Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace NNReal

noncomputable section
namespace LinearFlow

variable {n ℓ : ℕ} {F : Point n → ℝ} {O : Set (Point n)} {c : ClassData n ℓ}

/-- Bounds at the entry time that depend only on the class. -/
theorem ClassData.exists_entry_bound (V : c.Valid F O) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ closure c.B,
    ‖y‖ ≤ M ∧ (∀ a, ‖jet F (c.D.blk a) (y, Real.exp c.s₀)‖ ≤ M) ∧
      ∀ i : Fin n, |scaleOf F c.D.c i (y, Real.exp c.s₀)| ≤ M := by
  have hpair : ContinuousOn (fun y : Point n => (y, Real.exp c.s₀)) (closure c.B) :=
    continuousOn_id.prodMk continuousOn_const
  have hmaps : MapsTo (fun y : Point n => (y, Real.exp c.s₀)) (closure c.B) (O ×ˢ (univ : Set ℝ)) :=
    fun y hy => ⟨V.subset hy, mem_univ _⟩
  obtain ⟨M₀, hM₀⟩ := V.compact.exists_bound_of_continuousOn continuousOn_id
  have h1 : ∀ a, ∃ M₁, ∀ y ∈ closure c.B, ‖jet F (c.D.blk a) (y, Real.exp c.s₀)‖ ≤ M₁ := fun a =>
    V.compact.exists_bound_of_continuousOn
      ((analytic_jet V.analytic (c.D.blk a)).continuousOn.comp hpair hmaps)
  have h2 : ∀ i : Fin n, ∃ M₂, ∀ y ∈ closure c.B, ‖scaleOf F c.D.c i (y, Real.exp c.s₀)‖ ≤ M₂ := fun i =>
    V.compact.exists_bound_of_continuousOn
      ((continuousOn_scaleOf V.analytic c.D.c i).comp hpair hmaps)
  choose M₁ hM₁ using h1
  choose M₂ hM₂ using h2
  refine ⟨|M₀| + ∑ a, |M₁ a| + ∑ i, |M₂ i|, by positivity, fun y hy => ⟨?_, fun a => ?_, fun i => ?_⟩⟩
  · have h3 : 0 ≤ ∑ a, |M₁ a| := by positivity
    have h4 : 0 ≤ ∑ i, |M₂ i| := by positivity
    have h5 := (hM₀ y hy).trans (le_abs_self _)
    simp only [id] at h5
    linarith
  · have h3 : |M₁ a| ≤ ∑ a, |M₁ a| :=
      Finset.single_le_sum (f := fun a => |M₁ a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have h4 : 0 ≤ ∑ i, |M₂ i| := by positivity
    linarith [(hM₁ a y hy).trans (le_abs_self _), abs_nonneg M₀]
  · have h3 : |M₂ i| ≤ ∑ i, |M₂ i| :=
      Finset.single_le_sum (f := fun i => |M₂ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h4 : 0 ≤ ∑ a, |M₁ a| := by positivity
    have h5 := (hM₂ i y hy).trans (le_abs_self _)
    rw [Real.norm_eq_abs] at h5
    linarith [abs_nonneg M₀]

/-- **Section 6 for one class.** The states at the entry time have covers whose exponent is
the right side of (6.1): `(n - k₊ - k₀) + ((k₀ - ℓ) β + ρ)/(β - γ)`, where `n - k₊ - k₀` is the
number of negative diagonal entries and `k₀ - ℓ` the dimension of the kernel of `Ξ U_0`. -/
theorem ClassData.hasCovers (V : c.Valid F O) : ∃ C : ℝ, 0 < C ∧
    HasCovers {y | ∃ x, c.Mem F O x ∧ logTime x c.s₀ = y} (c.β - c.γ)
      (c.ρ + (c.β - c.γ) * Fintype.card {a : Fin n // c.D.A a < 0} +
        c.β * Module.finrank ℝ c.strip) C := by
  classical
  obtain ⟨C₃, hC₃, hdiam⟩ := ClassData.diam_bound V
  obtain ⟨M, hM0, hM⟩ := ClassData.exists_entry_bound V
  have hs₀ : 0 < c.s₀ := by linarith [V.s₀_ge]
  have hβγ : 0 < c.β - c.γ := by linarith [V.γ_lt]
  have hβ : 0 < c.β := V.γ_pos.trans V.γ_lt
  -- the divisor curves
  obtain ⟨C₁, hC₁, hcodes⟩ := exists_codes n (L₀ := Real.log (max M 1) + c.s₀) V.ω_pos V.ω_le V.ϑ_pos
    V.rate V.χ_mem c.s₀
  let N₁ := Fintype.card {a : Fin n // c.D.A a < 0}
  let d₂ := Module.finrank ℝ c.strip
  let e : OrthonormalBasis (Fin d₂) ℝ c.strip := stdOrthonormalBasis ℝ c.strip
  have hd₂n : d₂ ≤ n := by
    have := Submodule.finrank_le c.strip
    simpa using this
  let C₅ : ℝ := C₁ * (2 * M + 2) ^ N₁ * (2 * M + 2) ^ d₂
  refine ⟨C₅ + C₃, by positivity, fun T => ?_⟩
  obtain ⟨𝒞, hcard, hreg, happ⟩ := hcodes T
  have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
  set ς₀ := Real.exp (-(c.β - c.γ) * T) with hς₀
  set ς₁ := Real.exp (-c.β * T) with hς₁
  have hς₀pos : 0 < ς₀ := Real.exp_pos _
  have hς₁pos : 0 < ς₁ := Real.exp_pos _
  have hς₀1 : ς₀ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hς₁1 : ς₁ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  obtain ⟨G₁, hG₁, hG₁m⟩ := exists_grid {a : Fin n // c.D.A a < 0} hM0 hς₀pos hς₀1
  obtain ⟨G₂, hG₂, hG₂m⟩ := exists_grid (Fin d₂) hM0 hς₁pos hς₁1
  -- the parts
  let Part : (Fin n → ℝ → ℝ) × (({a : Fin n // c.D.A a < 0} → ℤ) × (Fin d₂ → ℤ)) → Set (Point n) :=
    fun idx => {y | ∃ x, c.Mem F O x ∧ logTime x c.s₀ = y ∧ c.Follows F idx.1 T x ∧
      (∀ a, ⌊ycurve F c.D c.ι idx.1 x c.s₀ a.1 / ς₀⌋ = idx.2.1 a) ∧
      ∀ j, ⌊⟪(e j : Point n), ycurve F c.D c.ι idx.1 x (c.s₀ + T)⟫ / ς₁⌋ = idx.2.2 j}
  refine ⟨(𝒞 ×ˢ (G₁ ×ˢ G₂)).image Part, ?_, ?_, ?_⟩
  · -- the number of parts
    have h1 : (((𝒞 ×ˢ (G₁ ×ˢ G₂)).image Part).card : ℝ) ≤ 𝒞.card * (G₁.card * G₂.card) := by
      have := Finset.card_image_le (s := 𝒞 ×ˢ (G₁ ×ˢ G₂)) (f := Part)
      rw [Finset.card_product, Finset.card_product] at this
      exact_mod_cast this
    rw [Fintype.card_fin] at hG₂
    have e1 : ((2 * M + 2) / ς₀) ^ N₁ = (2 * M + 2) ^ N₁ * Real.exp ((c.β - c.γ) * N₁ * T) := by
      rw [div_pow, div_eq_mul_inv]
      congr 1
      rw [hς₀, ← Real.exp_natCast_mul, ← Real.exp_neg]; ring_nf
    have e2 : ((2 * M + 2) / ς₁) ^ d₂ = (2 * M + 2) ^ d₂ * Real.exp (c.β * d₂ * T) := by
      rw [div_pow, div_eq_mul_inv]
      congr 1
      rw [hς₁, ← Real.exp_natCast_mul, ← Real.exp_neg]; ring_nf
    have hG₁' : (G₁.card : ℝ) ≤ (2 * M + 2) ^ N₁ * Real.exp ((c.β - c.γ) * N₁ * T) := e1 ▸ hG₁
    have hG₂' : (G₂.card : ℝ) ≤ (2 * M + 2) ^ d₂ * Real.exp (c.β * d₂ * T) := e2 ▸ hG₂
    calc _ ≤ (𝒞.card : ℝ) * (G₁.card * G₂.card) := h1
      _ ≤ (C₁ * Real.exp (c.ρ * T)) * (((2 * M + 2) ^ N₁ * Real.exp ((c.β - c.γ) * N₁ * T)) *
            ((2 * M + 2) ^ d₂ * Real.exp (c.β * d₂ * T))) := by gcongr
      _ = C₅ * Real.exp ((c.ρ + (c.β - c.γ) * N₁ + c.β * d₂) * T) := by
          have e3 : Real.exp ((c.ρ + (c.β - c.γ) * N₁ + c.β * d₂) * T) =
              Real.exp (c.ρ * T) * Real.exp ((c.β - c.γ) * N₁ * T) * Real.exp (c.β * d₂ * T) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          rw [e3]; simp only [C₅]; ring
      _ ≤ _ := by gcongr; linarith
  · -- the parts cover
    rintro y ⟨x, hx, rfl⟩
    have hs₀I : c.s₀ ∈ Icc c.s₀ (c.s₀ + T) := ⟨le_rfl, by linarith⟩
    have hs₁I : c.s₀ + T ∈ Icc c.s₀ (c.s₀ + T) := ⟨by linarith, le_rfl⟩
    let l : Fin n → ℝ → ℝ := fun i s => Real.log (c.D.scN F (state x s) i) - c.χ i * s
    have hl0 : ∀ i, |l i c.s₀| ≤ Real.log (max M 1) + c.s₀ := by
      intro i
      have h1 := hx.scale_ge c.s₀ le_rfl i
      have h2 : c.D.scN F (state x c.s₀) i ≤ max M 1 := by
        unfold FrameData.scN
        split_ifs
        · exact ((le_abs_self _).trans ((hM _ (subset_closure (hx.ball c.s₀ le_rfl))).2.2 i)).trans
            (le_max_left _ _)
        · exact le_max_right _ _
      have h3 := Real.log_nonneg h1
      have h4 := Real.log_le_log (by linarith) h2
      have h5 := V.χ_mem i
      have h6 : 0 ≤ c.χ i * c.s₀ := mul_nonneg h5.1 hs₀.le
      have h7 : c.χ i * c.s₀ ≤ c.s₀ := mul_le_of_le_one_left hs₀.le h5.2
      rw [abs_le]
      constructor <;> simp only [l] <;> linarith
    obtain ⟨lam, hlam, hlapp⟩ := happ l hl0 fun i s hs s' hs' => hx.slope i s hs s' hs'
    have hf : c.Follows F lam T x := fun i s hs => by
      have := hlapp i s hs
      simpa only [l, add_sub_cancel] using this
    refine ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem Part (a := (lam,
      ((fun a => ⌊ycurve F c.D c.ι lam x c.s₀ a.1 / ς₀⌋),
       fun j => ⌊⟪(e j : Point n), ycurve F c.D c.ι lam x (c.s₀ + T)⟫ / ς₁⌋)))
      (Finset.mem_product.2 ⟨hlam, Finset.mem_product.2 ⟨?_, ?_⟩⟩)),
      ⟨x, hx, rfl, hf, fun _ => rfl, fun _ => rfl⟩⟩
    · -- the negative coordinates are bounded
      refine hG₁m (fun a => ycurve F c.D c.ι lam x c.s₀ a.1) fun a => ?_
      have h1 := (hM _ (subset_closure (hx.ball c.s₀ le_rfl))).2.1 a.1
      have h2 := (hx.follow V hf hs₀I).2 (c.D.blk a.1)
      show |⟪c.D.U a.1, jet F (c.D.blk a.1) (state x c.s₀)⟫ /
        divs (extD (muCurve c.ι lam c.s₀)) (c.D.blk a.1)| ≤ M
      rw [abs_div, abs_of_pos (by linarith : 0 < divs (extD (muCurve c.ι lam c.s₀)) (c.D.blk a.1))]
      refine (div_le_self (abs_nonneg _) h2).trans ((abs_real_inner_le_norm _ _).trans ?_)
      rw [V.frame.1 a.1, one_mul]; exact h1
    · -- the strip coordinates are bounded
      refine hG₂m (fun j => ⟪(e j : Point n), ycurve F c.D c.ι lam x (c.s₀ + T)⟫) fun j => ?_
      have hej : (e j : Point n) ∈ kerSub c.D.blk c.D.A := (e j).2.1
      have h1 : ⟪(e j : Point n), ycurve F c.D c.ι lam x (c.s₀ + T)⟫ =
          ⟪(e j : Point n), blockPart c.D.blk 0 (ycurve F c.D c.ι lam x (c.s₀ + T))⟫ := by
        rw [PiLp.inner_apply, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [blockPart_apply]
        by_cases ha : c.D.blk a = 0
        · rw [ite_eq_left ha]
        · have : (e j : Point n) a = 0 := hej a fun h => ha h.1
          rw [this]; simp
      rw [h1]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h2 : ‖(e j : Point n)‖ = 1 := e.orthonormal.1 j
      rw [h2, one_mul]
      refine (hx.norm_y_block V hf hs₁I 0).trans ?_
      exact (hM _ (subset_closure (hx.ball _ hs₁I.1))).1
  · -- the parts are small
    intro A hA
    obtain ⟨⟨lam, u, w⟩, hidx, rfl⟩ := Finset.mem_image.1 hA
    have hlam := (Finset.mem_product.1 hidx).1
    rintro _ ⟨x, hx, rfl, hf, hu, hw⟩ _ ⟨x', hx', rfl, hf', hu', hw'⟩
    have h1 := hdiam T lam (fun i => (hreg lam hlam i).1) (fun i => (hreg lam hlam i).2) x' x hx' hx hf' hf
      (fun a ha => abs_sub_le_of_floor_eq hς₀pos ((hu ⟨a, ha⟩).trans (hu' ⟨a, ha⟩).symm)) (by
        refine (norm_starProjection_le e _ (r := ς₁) fun j => ?_).trans ?_
        · rw [inner_sub_right]
          exact abs_sub_le_of_floor_eq hς₁pos ((hw j).trans (hw' j).symm)
        · have : (d₂ : ℝ) ≤ n := by exact_mod_cast hd₂n
          gcongr)
    rw [dist_eq_norm]
    refine h1.trans ?_
    have h2 : 0 ≤ C₅ := by positivity
    gcongr; linarith

end LinearFlow
