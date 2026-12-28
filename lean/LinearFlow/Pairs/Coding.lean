module

public import LinearFlow.Pairs.Pieces
public import LinearFlow.Pairs.Curves

/-!
# Section 5.3: pieces, boxes and common divisors along a solution
-/

@[expose] public section


open Set Filter Topology WithLp
open DefinableGradient DefinableGradient.Formula DefinableGradient.Minimum
  DefinableGradient.OMinimal

noncomputable section
namespace LinearFlow

variable {n : ℕ} {S : OMinimal} {F : Point n → ℝ} {D : FrameData n} {B : Set (Point n)}
  {x : ℝ → Point n}

/-- The scales `a_0, …, a_{m-1}`, completed by `1` to a vector in `ℝⁿ`. -/
def FrameData.scN (D : FrameData n) (F : Point n → ℝ) (p : Point n × ℝ) (i : Fin n) : ℝ :=
  if (i : ℕ) < D.m then scaleOf F D.c i p else 1

/-- The parameter `(q, μ)` with `μ_{i+1} = v_i a_i`. -/
def FrameData.env (D : FrameData n) (F : Point n → ℝ) (p : Point n × ℝ) (v : Fin n → ℝ) : Env n :=
  (p.2, fun i => v i * D.scN F p i)

theorem scN_nonneg (p : Point n × ℝ) (i : Fin n) : 0 ≤ D.scN F p i := by
  unfold FrameData.scN; split_ifs
  · exact scaleOf_nonneg _ _ _ _
  · exact zero_le_one

/-- Divisors `μ_{i+1} = v_i a_i` with `v ∈ (1,2)ⁿ` satisfy (4.4). -/
theorem admissible_env (hmn : D.m ≤ n) (p : Point n × ℝ) {v : Fin n → ℝ}
    (hv : ∀ i, v i ∈ Icc (1:ℝ) 2) : Admissible D.m (D.sc F p.1 p.2) (extD (D.env F p v).2) := by
  intro i hi
  have hin : i < n := lt_of_lt_of_le hi hmn
  have h1 : extD (D.env F p v).2 i = v ⟨i, hin⟩ * scaleOf F D.c i p := by
    simp [extD, hin, FrameData.env, FrameData.scN, hi]
  have h2 := scaleOf_nonneg F D.c i p
  rw [h1]
  show scaleOf F D.c i p ≤ _ ∧ _ ≤ 2 * scaleOf F D.c i p
  exact ⟨le_mul_of_one_le_left h2 (hv ⟨i, hin⟩).1, mul_le_mul_of_nonneg_right (hv ⟨i, hin⟩).2 h2⟩

/-- **The choice in item (8).** If every admissible choice of divisors lands in one of finitely
many definable pieces for large `s`, there are one piece and one rational box such that all
divisors from the box land in this piece for all large `s`. -/
theorem exists_piece_box (hn : 0 < n) (hB : IsOpen B) (hF : AnalyticOnNhd ℝ F B)
    (hFd : S.DefScalar B F) (hT : Tame S x) (hxB : ∀ᶠ s in atTop, logTime x s ∈ B) {K : ℕ}
    {Q : Fin K → Env n × Point n → Prop} (hQ : ∀ k, DefP S (Q k))
    (hcov : ∀ᶠ s in atTop, ∀ v : Fin n → ℝ, (∀ i, v i ∈ Ioo (1:ℝ) 2) →
      ∃ k, Q k (D.env F (state x s) v, logTime x s)) :
    ∃ (b : Fin n → ℚ × ℚ) (k : Fin K), GoodBox b ∧
      ∀ᶠ s in atTop, ∀ v, InBox b v → Q k (D.env F (state x s) v, logTime x s) := by
  classical
  -- a total definable version of the scales
  let sN : Point n × ℝ → Fin n → ℝ := fun p i =>
    if (i : ℕ) < D.m then (B ×ˢ (univ : Set ℝ)).indicator (scaleOf F D.c i) p else 1
  have hsN : ∀ i, Dfn S fun p => sN p i := fun i => by
    by_cases hi : (i : ℕ) < D.m
    · simpa [sN, hi] using dfn_scale (S := S) hn hB hF hFd D.c i
    · simpa [sN, hi] using (Dfn.const (S := S) (X := Point n × ℝ) (1:ℝ))
  have hsNe : ∀ p : Point n × ℝ, p.1 ∈ B → sN p = D.scN F p := fun p hp => by
    funext i
    simp only [sN, FrameData.scN]
    split_ifs
    · exact indicator_of_mem (show p ∈ B ×ˢ (univ : Set ℝ) from ⟨hp, mem_univ _⟩) _
    · rfl
  let P : Fin K → Point n × ℝ → (Fin n → ℝ) → Prop := fun k p v =>
    Q k ((p.2, fun i => v i * sN p i), p.1)
  have hP : ∀ k, DefP S fun z : (Point n × ℝ) × (Fin n → ℝ) => P k z.1 z.2 := fun k => by
    refine (hQ k).comp (f := fun z : (Point n × ℝ) × (Fin n → ℝ) =>
      (((z.1.2, fun i => z.2 i * sN z.1 i) : Env n), z.1.1)) ?_
    refine Dfn.prodMk (Dfn.prodMk (by fun_prop) (Dfn.pi fun i => ?_)) (by fun_prop)
    have h1 : Dfn S fun z : (Point n × ℝ) × (Fin n → ℝ) => z.2 i := by fun_prop
    exact h1.mul ((hsN i).comp Dfn.fst)
  have hPe : ∀ k s v, logTime x s ∈ B →
      (P k (state x s) v ↔ Q k (D.env F (state x s) v, logTime x s)) := fun k s v hs => by
    show Q k (((state x s).2, fun i => v i * sN (state x s) i), logTime x s) ↔ _
    rw [hsNe _ hs]
    rfl
  obtain ⟨𝓑, hgood, h𝓑⟩ := exists_monochromatic_box (X := Point n × ℝ) n hP
  -- at each large time some box of the list is monochromatic
  have h1 : ∀ᶠ s in atTop, ∃ bk ∈ 𝓑 ×ˢ (Finset.univ : Finset (Fin K)),
      ∀ v, InBox bk.1 v → P bk.2 (state x s) v := by
    filter_upwards [hcov, hxB] with s hs hsB
    obtain ⟨b, hb, k, hk⟩ := h𝓑 (state x s) fun v hv => by
      obtain ⟨k, hk⟩ := hs v hv
      exact ⟨k, (hPe k s v hsB).2 hk⟩
    exact ⟨(b, k), Finset.mem_product.2 ⟨hb, Finset.mem_univ _⟩, hk⟩
  -- one choice works for all large times
  have h2 : ∃ bk ∈ 𝓑 ×ˢ (Finset.univ : Finset (Fin K)),
      ∀ᶠ s in atTop, ∀ v, InBox bk.1 v → P bk.2 (state x s) v := by
    by_contra hcon
    push Not at hcon
    have h3 : ∀ bk ∈ 𝓑 ×ˢ (Finset.univ : Finset (Fin K)),
        ∀ᶠ s in atTop, ¬ ∀ v, InBox bk.1 v → P bk.2 (state x s) v := by
      intro bk hbk
      have hd : DefP S fun p : Point n × ℝ => ∀ v : Fin n → ℝ, InBox bk.1 v → P bk.2 p v := by
        refine DefP.forall (DefP.imp ?_ (hP bk.2))
        exact DefP.forall_fin fun i => DefP.and (DefP.lt (by fun_prop) (by fun_prop))
          (DefP.lt (by fun_prop) (by fun_prop))
      refine (hT.decided _ hd).resolve_left ?_
      exact not_eventually.2 (by simpa using hcon bk hbk)
    obtain ⟨s, hs1, bk, hbk, hs2⟩ := (((Finset.eventually_all _).2 h3).and h1).exists
    exact hs1 bk hbk hs2
  obtain ⟨⟨b, k⟩, hbk, h3⟩ := h2
  refine ⟨b, k, hgood b (Finset.mem_product.1 hbk).1, ?_⟩
  filter_upwards [h3, hxB] with s hs hsB v hv using (hPe k s v hsB).1 (hs v hv)

/-- The numbers `ι ∈ 𝓘` and `ϑ > 0` in (5.3), depending only on the box. -/
theorem exists_center (b : Fin n → ℚ × ℚ) (hb : GoodBox b) :
    ∃ (ι : Fin n → ℝ) (ϑ : ℝ), 0 < ϑ ∧ (∀ i, 0 < ι i) ∧
      ∀ τ : Fin n → ℝ, (∀ i, |τ i| ≤ ϑ) → InBox b fun i => ι i * Real.exp (τ i) := by
  let ι : Fin n → ℝ := fun i => (((b i).1 : ℝ) + (b i).2) / 2
  have hι : ∀ i, ((b i).1 : ℝ) < ι i ∧ ι i < ((b i).2 : ℝ) := fun i => by
    have h1 : ((b i).1 : ℝ) < ((b i).2 : ℝ) := by exact_mod_cast (hb i).2.1
    simp only [ι]; constructor <;> linarith
  have hpos : ∀ i, 0 < ι i := fun i => by
    have h1 : (1:ℝ) ≤ ((b i).1 : ℝ) := by exact_mod_cast (hb i).1
    linarith [(hι i).1]
  have h1 : ∀ i, ∃ ϑ > 0, ∀ τ : ℝ, |τ| ≤ ϑ →
      ((b i).1 : ℝ) < ι i * Real.exp τ ∧ ι i * Real.exp τ < ((b i).2 : ℝ) := by
    intro i
    have hc : ContinuousAt (fun τ => ι i * Real.exp τ) 0 := by fun_prop
    have h2 : ∀ᶠ τ in 𝓝 (0:ℝ), ι i * Real.exp τ ∈ Ioo ((b i).1 : ℝ) ((b i).2 : ℝ) :=
      hc.eventually_mem (Ioo_mem_nhds (by simpa using (hι i).1) (by simpa using (hι i).2))
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨r / 2, by positivity, fun τ hτ => hr' ?_⟩
    rw [Real.dist_eq, sub_zero]; linarith
  choose ϑ hϑ0 hϑ using h1
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨ι, 1, one_pos, hpos, fun τ _ i => hn.elim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min ϑ
    exact ⟨ι, ϑ i₀, hϑ0 i₀, hpos, fun τ hτ i => hϑ i (τ i) ((hτ i).trans (hi₀ i))⟩

/-- The divisor curve `μ_i(s) = ι_i exp(λ_i(s))` built from a coded curve. -/
def muCurve (ι : Fin n → ℝ) (lam : Fin n → ℝ → ℝ) (s : ℝ) (i : Fin n) : ℝ := ι i * Real.exp (lam i s)

/-- If `λ_i` is within `ϑ` of `log a_i`, the parameter `(q, μ(s))` comes from the box. -/
theorem env_eq_muCurve {b : Fin n → ℚ × ℚ} {ι : Fin n → ℝ} {ϑ : ℝ}
    (hbox : ∀ τ : Fin n → ℝ, (∀ i, |τ i| ≤ ϑ) → InBox b fun i => ι i * Real.exp (τ i))
    {lam : Fin n → ℝ → ℝ} {s : ℝ} (hpos : ∀ i, 0 < D.scN F (state x s) i)
    (happ : ∀ i, |lam i s - Real.log (D.scN F (state x s) i)| ≤ ϑ) :
    ∃ v, InBox b v ∧ D.env F (state x s) v = (Real.exp s, muCurve ι lam s) := by
  refine ⟨_, hbox (fun i => lam i s - Real.log (D.scN F (state x s) i)) happ, ?_⟩
  refine Prod.ext rfl (funext fun i => ?_)
  show ι i * Real.exp (lam i s - Real.log (D.scN F (state x s) i)) * D.scN F (state x s) i =
    ι i * Real.exp (lam i s)
  rw [Real.exp_sub, Real.exp_log (hpos i)]
  have := (hpos i).ne'
  field_simp

end LinearFlow
