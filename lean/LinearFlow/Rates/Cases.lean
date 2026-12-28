module

public import LinearFlow.Rates.Local

/-!
# The two cases of Proposition 10.1 with the smaller exponents

`T` is a family of matrices in the bases of (7.4) that tends to the critical product `diag(S, 0)`, and
`E = T - M`. If the lower right block of `T` is the one of a matrix of rank `r`, the loss deviates from its
critical value by `O(g²)`. If `M_⊥` has a one-sided inverse, it deviates by `O(g^{N/(N-1)})`.
-/

@[expose] public section


open Matrix Set Filter Topology Asymptotics

noncomputable section
namespace LinearFlow

variable {α : Type*} {l : Filter α} {r bo bi : ℕ} {σ : Fin r → ℝ} {s : ℕ → ℝ}

namespace OM
variable {a b c e : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype e] {h h' : α → ℝ}

theorem b₁₁ {A : α → Matrix (a ⊕ b) (c ⊕ e) ℝ} (hA : OM l A h) : OM l (fun x => (A x).toBlocks₁₁) h :=
  OM.of_entries fun i j => hA.entry (Sum.inl i) (Sum.inl j)
theorem b₁₂ {A : α → Matrix (a ⊕ b) (c ⊕ e) ℝ} (hA : OM l A h) : OM l (fun x => (A x).toBlocks₁₂) h :=
  OM.of_entries fun i j => hA.entry (Sum.inl i) (Sum.inr j)
theorem b₂₁ {A : α → Matrix (a ⊕ b) (c ⊕ e) ℝ} (hA : OM l A h) : OM l (fun x => (A x).toBlocks₂₁) h :=
  OM.of_entries fun i j => hA.entry (Sum.inr i) (Sum.inl j)
theorem b₂₂ {A : α → Matrix (a ⊕ b) (c ⊕ e) ℝ} (hA : OM l A h) : OM l (fun x => (A x).toBlocks₂₂) h :=
  OM.of_entries fun i j => hA.entry (Sum.inr i) (Sum.inr j)

theorem ip {A : α → Matrix a c ℝ} {B : α → Matrix a c ℝ} (hA : OM l A h) (hB : OM l B h') :
    (fun x => LinearFlow.ip (A x) (B x)) =O[l] fun x => h x * h' x :=
  (IsBigO.of_bound 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, one_mul]
    exact (abs_ip_le _ _).trans (le_abs_self _))).trans (IsBigO.mul hA hB)

end OM

theorem mul_blocks {a b c e a' b' : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype e] [Fintype a'] [Fintype b']
    (A : Matrix (a ⊕ b) (c ⊕ e) ℝ) (B : Matrix (c ⊕ e) (a' ⊕ b') ℝ) :
    (A * B).toBlocks₂₁ = A.toBlocks₂₁ * B.toBlocks₁₁ + A.toBlocks₂₂ * B.toBlocks₂₁ ∧
      (A * B).toBlocks₂₂ = A.toBlocks₂₁ * B.toBlocks₁₂ + A.toBlocks₂₂ * B.toBlocks₂₂ := by
  conv => rw [← Matrix.fromBlocks_toBlocks A, ← Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_multiply]
  simp

theorem fdev_blocks (T : BM r bo bi) : (fdev σ T).toBlocks₁₁ = T.toBlocks₁₁ - Matrix.diagonal σ ∧
    (fdev σ T).toBlocks₁₂ = T.toBlocks₁₂ ∧ (fdev σ T).toBlocks₂₁ = T.toBlocks₂₁ ∧ (fdev σ T).toBlocks₂₂ = 0 :=
  ⟨by ext i j; exact fdev_ll T i j, by ext i j; exact fdev_lr T i j, by ext i j; exact fdev_rl T i j,
    by ext i j; exact fdev_rr T i j⟩

/-- The blocks of `E = T - M`. -/
theorem err_blocks (T : BM r bo bi) : (T - blk bo bi σ s).toBlocks₁₁ = T.toBlocks₁₁ - Matrix.diagonal σ ∧
    (T - blk bo bi σ s).toBlocks₁₂ = T.toBlocks₁₂ ∧ (T - blk bo bi σ s).toBlocks₂₁ = T.toBlocks₂₁ ∧
      (T - blk bo bi σ s).toBlocks₂₂ = T.toBlocks₂₂ - rdiag bo bi s :=
  ⟨rfl, by ext i j; exact sub_zero _, by ext i j; exact sub_zero _, rfl⟩

/-- The deviation of the loss from the critical value. -/
theorem loss_dev (T : BM r bo bi) : 1 / 2 * ip (T - blk bo bi σ s) (T - blk bo bi σ s) -
      1 / 2 * ip (rdiag bo bi s) (rdiag bo bi s) =
    1 / 2 * ip (fdev σ T) (fdev σ T) + (ip T.toBlocks₂₂ (T.toBlocks₂₂ - rdiag bo bi s) -
      1 / 2 * ip T.toBlocks₂₂ T.toBlocks₂₂) := by
  obtain ⟨e1, e2, e3, e4⟩ := err_blocks (σ := σ) (s := s) T
  obtain ⟨f1, f2, f3, f4⟩ := fdev_blocks (σ := σ) T
  rw [ip_blocks (T - blk bo bi σ s), ip_blocks (fdev σ T), e1, e2, e3, e4, f1, f2, f3, f4]
  generalize T.toBlocks₂₂ = q
  generalize rdiag bo bi s = m
  generalize T.toBlocks₁₁ - Matrix.diagonal σ = a
  have h1 : ip (q - m) (q - m) = ip q q - 2 * ip q m + ip m m := by
    rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_comm m q]; ring
  rw [h1, ip_sub_right, ip_zero_left]
  ring

/-- **The case `r = r_max`.** -/
theorem dev_of_full_rank {T : α → BM r bo bi} {g : α → ℝ} (hg : g =O[l] fun _ => (1:ℝ))
    (hR : OM l (fun x => (T x).toBlocks₁₁⁻¹) fun _ => 1)
    (hrank : ∀ᶠ x in l, (T x).toBlocks₂₂ = (T x).toBlocks₂₁ * (T x).toBlocks₁₁⁻¹ * (T x).toBlocks₁₂)
    (hD : OM l (fun x => fdev σ (T x)) g) :
    (fun x => 1 / 2 * ip (T x - blk bo bi σ s) (T x - blk bo bi σ s) - 1 / 2 * ip (rdiag bo bi s) (rdiag bo bi s)) =O[l]
      fun x => g x * g x := by
  have hb : OM l (fun x => (T x).toBlocks₁₂) g := hD.b₁₂.congr' (Eventually.of_forall fun x => (fdev_blocks _).2.1.symm)
  have hc : OM l (fun x => (T x).toBlocks₂₁) g := hD.b₂₁.congr' (Eventually.of_forall fun x => (fdev_blocks _).2.2.1.symm)
  have hq : OM l (fun x => (T x).toBlocks₂₂) fun x => g x * g x := by
    refine (((hc.mul hR).mul hb).congr' hrank).mono ?_
    simp only [mul_one]; exact isBigO_refl _ _
  have hgg : (fun x => g x * g x) =O[l] fun _ => (1:ℝ) := by simpa using hg.mul hg
  have hq1 : OM l (fun x => (T x).toBlocks₂₂ - rdiag bo bi s) fun _ => 1 := (hq.mono hgg).sub (OM.const _)
  have h1 := (hD.ip hD).const_mul_left (1 / 2)
  have h2 := hq.ip hq1
  have h3 := (hq.ip (hq.mono hgg)).const_mul_left (1 / 2)
  simp only [mul_one] at h2 h3
  exact (h1.add (h2.sub h3)).congr_left fun x => (loss_dev (T x)).symm

/-- **The case of a left inverse of `M_⊥`.** Here `g = u^L` and `N = L + 1`. -/
theorem dev_of_left_inverse {L : ℕ} (hL : 1 ≤ L) {N₀ : Matrix (Fin bi) (Fin bo) ℝ} (hN : N₀ * rdiag bo bi s = 1)
    {T : α → BM r bo bi} {u : α → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hu : Tendsto u l (𝓝 0))
    (hT : ∀ i j, Tendsto (fun x => T x (Sum.inr i) (Sum.inr j)) l (𝓝 0))
    (hD : OM l (fun x => fdev σ (T x)) fun x => u x ^ L)
    (h1 : OM l (fun x => (T x - blk bo bi σ s) * (T x)ᵀ) fun x => u x ^ L)
    (h2 : OM l (fun x => (T x)ᵀ * (T x - blk bo bi σ s)) fun x => u x ^ L)
    (h3 : OM l (fun x => (T x - blk bo bi σ s) * ((T x)ᵀ * (T x - blk bo bi σ s)) ^ L) fun x => (u x ^ L) ^ (L + 1)) :
    (fun x => 1 / 2 * ip (T x - blk bo bi σ s) (T x - blk bo bi σ s) - 1 / 2 * ip (rdiag bo bi s) (rdiag bo bi s)) =O[l]
      fun x => u x ^ (L + 1) := by
  let g : α → ℝ := fun x => u x ^ L
  let q : α → Matrix (Fin bo) (Fin bi) ℝ := fun x => (T x).toBlocks₂₂
  let P : α → Matrix (Fin bo) (Fin bi) ℝ := fun x => q x - rdiag bo bi s
  let S : α → Matrix (Fin r ⊕ Fin bi) (Fin r ⊕ Fin bi) ℝ := fun x => (T x)ᵀ * (T x - blk bo bi σ s)
  have hu1 : u =O[l] fun _ => (1:ℝ) := ((isLittleO_one_iff ℝ).2 hu).isBigO
  have hum : ∀ m : ℕ, (fun x => u x ^ m) =O[l] fun _ => (1:ℝ) := fun m => by
    have := hu1.pow m
    simp only [one_pow] at this; exact this
  have hg1 : g =O[l] fun _ => (1:ℝ) := hum L
  have ha : OM l (fun x => (T x).toBlocks₁₁ - Matrix.diagonal σ) g :=
    hD.b₁₁.congr' (Eventually.of_forall fun x => (fdev_blocks _).1.symm)
  have hb : OM l (fun x => (T x).toBlocks₁₂) g := hD.b₁₂.congr' (Eventually.of_forall fun x => (fdev_blocks _).2.1.symm)
  have hc : OM l (fun x => (T x).toBlocks₂₁) g := hD.b₂₁.congr' (Eventually.of_forall fun x => (fdev_blocks _).2.2.1.symm)
  have hq0 : (fun x => fn (q x)) =o[l] fun _ => (1:ℝ) := by
    refine IsBigO.trans_isLittleO (g := fun x => ∑ z : Fin bo × Fin bi, |q x z.1 z.2|) ?_ ?_
    · refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (fn_nonneg _)]
      exact (fn_le_sum _).trans (le_abs_self _)
    · exact IsLittleO.fun_sum fun z _ => ((isLittleO_one_iff ℝ).2 (hT z.1 z.2)).abs_left
  have hq1 : OM l q fun _ => 1 := hq0.isBigO
  have hP1 : OM l P fun _ => 1 := hq1.sub (OM.const _)
  -- `(Q - M_⊥) Qᵀ = O(g)`, and therefore `Q = O(g)`
  have hPq : OM l (fun x => P x * (q x)ᵀ) g := by
    have e1 : OM l (fun x => (T x).toBlocks₂₁ * ((T x).toBlocks₂₁)ᵀ) g :=
      (hc.mul (hc.transpose.mono hg1)).mono (by simpa using isBigO_refl g l)
    refine (h1.b₂₂.sub e1).congr' (Eventually.of_forall fun x => ?_)
    rw [(mul_blocks _ _).2, (err_blocks _).2.2.1, (err_blocks _).2.2.2]
    show P x * (q x)ᵀ = (T x).toBlocks₂₁ * ((T x).toBlocks₂₁)ᵀ + P x * (q x)ᵀ - (T x).toBlocks₂₁ * ((T x).toBlocks₂₁)ᵀ
    abel
  have hNP : ∀ x, N₀ * P x = N₀ * q x - 1 := fun x => by rw [Matrix.mul_sub, hN]
  have hq : OM l q g := by
    let F : Bool → α → ℝ := fun b x => if b then fn (N₀ * q x * (q x)ᵀ) else fn (N₀ * (P x * (q x)ᵀ))
    refine Qo.absorb (δ := fun x => fn (q x)) (F := F) (fun b => ?_) (fun x => fn_nonneg _) (Eventually.of_forall fun x => ?_)
    · cases b
      · have : OM l (fun x => N₀ * (P x * (q x)ᵀ)) g := ((OM.const N₀).mul hPq).mono (by simpa using isBigO_refl g l)
        exact Qo.of_O this
      · refine Qo.of_o ?_
        have e1 : (fun x => fn (N₀ * q x * (q x)ᵀ)) =O[l] fun x => fn (q x) * fn (q x) := by
          have hqq : OM l q fun x => fn (q x) := isBigO_refl _ _
          have := ((OM.const (l := l) N₀).mul hqq).mul hqq.transpose
          simp only [one_mul] at this; exact this
        refine e1.trans_isLittleO ?_
        simpa using hq0.mul_isBigO (isBigO_refl (fun x => fn (q x)) l)
    · rw [Fintype.sum_bool]
      show fn (q x) ≤ |fn (N₀ * q x * (q x)ᵀ)| + |fn (N₀ * (P x * (q x)ᵀ))|
      rw [abs_of_nonneg (fn_nonneg _), abs_of_nonneg (fn_nonneg _), ← fn_transpose (q x)]
      have e1 : (q x)ᵀ = N₀ * q x * (q x)ᵀ + -(N₀ * (P x * (q x)ᵀ)) := by
        rw [← Matrix.mul_assoc N₀ (P x), hNP, Matrix.sub_mul, Matrix.one_mul]; abel
      conv_lhs => rw [e1]
      refine (fn_add_le _ _).trans ?_
      have e2 : fn (-(N₀ * (P x * (q x)ᵀ))) = fn (N₀ * (P x * (q x)ᵀ)) := by
        rw [← neg_one_smul ℝ, fn_smul]; simp
      rw [e2]
  -- the matrix `𝒜 = Qᵀ (Q - M_⊥)` and the lower right blocks of the powers of `Tᵀ E`
  let A : α → Matrix (Fin bi) (Fin bi) ℝ := fun x => (q x)ᵀ * P x
  have hAg : OM l A g := (hq.transpose.mul hP1).mono (by simpa using isBigO_refl g l)
  have hS21 : OM l (fun x => (S x).toBlocks₂₁) fun x => g x * g x := by
    refine ((hb.transpose.mul ha).add (hq.transpose.mul hc)).congr' (Eventually.of_forall fun x => ?_)
    show ((T x)ᵀ * (T x - blk bo bi σ s)).toBlocks₂₁ = _
    rw [(mul_blocks _ _).1, (err_blocks _).1, (err_blocks _).2.2.1]; rfl
  have hS22 : OM l (fun x => (S x).toBlocks₂₂ - A x) fun x => g x * g x := by
    refine (hb.transpose.mul hb).congr' (Eventually.of_forall fun x => ?_)
    show ((T x)ᵀ * (T x - blk bo bi σ s)).toBlocks₂₂ - A x = _
    rw [(mul_blocks _ _).2, (err_blocks _).2.1, (err_blocks _).2.2.2]
    show ((T x).toBlocks₁₂)ᵀ * (T x).toBlocks₁₂ + (q x)ᵀ * P x - (q x)ᵀ * P x = _
    abel
  have hSk : ∀ k, OM l (fun x => S x ^ k) fun x => g x ^ k := fun k => h2.pow k
  have hpow : ∀ k, OM l (fun x => (S x ^ k).toBlocks₂₁) (fun x => g x ^ (k + 1)) ∧
      OM l (fun x => (S x ^ k).toBlocks₂₂ - A x ^ k) fun x => g x ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      constructor
      · refine OM.of_entries fun i j => ?_
        simp [Matrix.toBlocks₂₁, isBigO_zero]
      · have : ∀ x, (S x ^ 0).toBlocks₂₂ - A x ^ 0 = 0 := fun x => by
          ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
        refine OM.of_entries fun i j => ?_
        simp only [this]; exact isBigO_zero _ _
    | succ k ih =>
      obtain ⟨i1, i2⟩ := ih
      have e : ∀ x, S x ^ (k + 1) = S x ^ k * S x := fun x => pow_succ _ _
      have p2 : (fun x => g x ^ k * (g x * g x)) =O[l] fun x => g x ^ (k + 1 + 1) :=
        (isBigO_refl _ l).congr_left fun x => by ring
      have p1 : (fun x => g x ^ (k + 1) * g x) =O[l] fun x => g x ^ (k + 1 + 1) :=
        (isBigO_refl _ l).congr_left fun x => by ring
      constructor
      · refine (((i1.mul h2.b₁₁).mono p1).add (((hSk k).b₂₂.mul hS21).mono p2)).congr' (Eventually.of_forall fun x => ?_)
        rw [e, (mul_blocks _ _).1]
      · refine ((((i1.mul h2.b₁₂).mono p1).add (((hSk k).b₂₂.mul hS22).mono p2)).add ((i2.mul hAg).mono p1)).congr'
          (Eventually.of_forall fun x => ?_)
        have h4 : (S x ^ k).toBlocks₂₂ * ((S x).toBlocks₂₂ - A x) + ((S x ^ k).toBlocks₂₂ - A x ^ k) * A x =
            (S x ^ k).toBlocks₂₂ * (S x).toBlocks₂₂ - A x ^ (k + 1) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, pow_succ (A x)]; abel
        rw [e, (mul_blocks _ _).2, add_assoc, h4]; abel
  -- `𝒜^L = O(g^(L+1))`
  have hAL : OM l (fun x => A x ^ L) fun x => g x ^ (L + 1) := by
    have p1 : (fun x => g x * g x ^ L) =O[l] fun x => g x ^ (L + 1) := (isBigO_refl _ l).congr_left fun x => by ring
    have e1 : OM l (fun x => P x * A x ^ L) fun x => g x ^ (L + 1) := by
      have f1 := (hc.mul (hSk L).b₁₂).mono p1
      have f2 := (hP1.mul (hpow L).2).mono (by simpa using isBigO_refl (fun x => g x ^ (L + 1)) l)
      refine ((h3.b₂₂.sub f1).sub f2).congr' (Eventually.of_forall fun x => ?_)
      show _ = ((T x - blk bo bi σ s) * S x ^ L).toBlocks₂₂ - _ - _
      rw [(mul_blocks _ _).2, (err_blocks _).2.2.1, (err_blocks _).2.2.2, Matrix.mul_sub]
      show P x * A x ^ L = (T x).toBlocks₂₁ * (S x ^ L).toBlocks₁₂ + P x * (S x ^ L).toBlocks₂₂ - _ - _
      abel
    have e2 := ((OM.const (l := l) N₀).mul e1).mono (by simpa using isBigO_refl (fun x => g x ^ (L + 1)) l)
    have e3 := (((OM.const (l := l) N₀).mul hq).mul (hAg.pow L)).mono (by simpa using p1)
    refine (e3.sub e2).congr' (Eventually.of_forall fun x => ?_)
    rw [← Matrix.mul_assoc N₀ (P x), hNP, Matrix.sub_mul, Matrix.one_mul]; abel
  -- the trace
  have htr : (fun x => (A x).trace) =O[l] fun x => u x ^ (L + 1) := by
    obtain ⟨C, hC, hb'⟩ := hAL.exists_pos
    refine IsBigO.of_bound ((Fintype.card (Fin bi) : ℝ) ^ 2 * max 1 C) ?_
    filter_upwards [hb'.bound] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (fn_nonneg _), abs_of_nonneg (pow_nonneg (pow_nonneg (hu0 x) _) _)] at hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hu0 x) _), mul_assoc]
    refine abs_trace_le_of_pow _ (by omega) (by have := hu0 x; positivity) (hx.trans ?_)
    have h4 : C ≤ max 1 C ^ L := (le_max_right 1 C).trans (le_self_pow₀ (le_max_left _ _) (by omega))
    calc C * (u x ^ L) ^ (L + 1) ≤ max 1 C ^ L * (u x ^ L) ^ (L + 1) :=
          mul_le_mul_of_nonneg_right h4 (pow_nonneg (pow_nonneg (hu0 x) _) _)
      _ = (max 1 C * u x ^ (L + 1)) ^ L := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  -- conclusion
  have hgg : (fun x => g x * g x) =O[l] fun x => u x ^ (L + 1) := by
    obtain ⟨m, hm⟩ : ∃ m, L + L = (L + 1) + m := ⟨L - 1, by omega⟩
    have e1 : (fun x => u x ^ (L + 1) * u x ^ m) =O[l] fun x => u x ^ (L + 1) := by
      simpa using (isBigO_refl (fun x => u x ^ (L + 1)) l).mul (hum m)
    refine e1.congr_left fun x => ?_
    show u x ^ (L + 1) * u x ^ m = u x ^ L * u x ^ L
    rw [← pow_add, ← pow_add, hm]
  have k1 := ((hD.ip hD).trans hgg).const_mul_left (1 / 2)
  have k2 := ((hq.ip hq).trans hgg).const_mul_left (1 / 2)
  refine (k1.add (htr.sub k2)).congr_left fun x => ?_
  rw [loss_dev (T x)]
  show _ + ((A x).trace - _) = _ + (ip (q x) (P x) - _)
  rw [ip_eq_trace (q x) (P x)]

theorem rdiag_transpose : (rdiag bo bi s)ᵀ = rdiag bi bo s := by
  ext i j
  simp only [Matrix.transpose_apply, rdiag, Matrix.of_apply]
  by_cases h : i.val = j.val
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem blk_transpose : (blk bo bi σ s)ᵀ = blk bi bo σ s := by
  rw [blk, Matrix.fromBlocks_transpose, rdiag_transpose, Matrix.diagonal_transpose, Matrix.transpose_zero,
    Matrix.transpose_zero]; rfl

theorem fdev_transpose (T : BM r bo bi) : (fdev σ T)ᵀ = fdev σ Tᵀ := by
  ext (i | i) (j | j)
  · rw [Matrix.transpose_apply, fdev_ll, fdev_ll, Matrix.transpose_apply]
    congr 1
    by_cases h : i = j
    · rw [h]
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
  · rw [Matrix.transpose_apply, fdev_rl, fdev_lr]; rfl
  · rw [Matrix.transpose_apply, fdev_lr, fdev_rl]; rfl
  · rw [Matrix.transpose_apply, fdev_rr, fdev_rr]

theorem chain_transpose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (E T : Matrix m n ℝ) (k : ℕ) :
    (E * (Tᵀ * E) ^ k)ᵀ = Eᵀ * (T * Eᵀ) ^ k := by
  have h : ∀ k : ℕ, Eᵀ * (T * Eᵀ) ^ k = (Eᵀ * T) ^ k * Eᵀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ]; simp only [Matrix.mul_assoc]
  rw [h, Matrix.transpose_mul, Matrix.transpose_pow, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- **The case of a right inverse of `M_⊥`**, by transposition. -/
theorem dev_of_right_inverse {L : ℕ} (hL : 1 ≤ L) {N₀ : Matrix (Fin bi) (Fin bo) ℝ} (hN : rdiag bo bi s * N₀ = 1)
    {T : α → BM r bo bi} {u : α → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hu : Tendsto u l (𝓝 0))
    (hT : ∀ i j, Tendsto (fun x => T x (Sum.inr i) (Sum.inr j)) l (𝓝 0))
    (hD : OM l (fun x => fdev σ (T x)) fun x => u x ^ L)
    (h1 : OM l (fun x => (T x - blk bo bi σ s) * (T x)ᵀ) fun x => u x ^ L)
    (h2 : OM l (fun x => (T x)ᵀ * (T x - blk bo bi σ s)) fun x => u x ^ L)
    (h3 : OM l (fun x => (T x - blk bo bi σ s) * ((T x)ᵀ * (T x - blk bo bi σ s)) ^ L) fun x => (u x ^ L) ^ (L + 1)) :
    (fun x => 1 / 2 * ip (T x - blk bo bi σ s) (T x - blk bo bi σ s) - 1 / 2 * ip (rdiag bo bi s) (rdiag bo bi s)) =O[l]
      fun x => u x ^ (L + 1) := by
  have he : ∀ x, (T x)ᵀ - blk bi bo σ s = (T x - blk bo bi σ s)ᵀ := fun x => by
    rw [Matrix.transpose_sub, blk_transpose]
  have hN' : N₀ᵀ * rdiag bi bo s = 1 := by
    rw [← rdiag_transpose, ← Matrix.transpose_mul, hN, Matrix.transpose_one]
  have h := dev_of_left_inverse (σ := σ) (s := s) hL hN' (T := fun x => (T x)ᵀ) hu0 hu (fun i j => hT j i)
    (hD.transpose.congr' (Eventually.of_forall fun x => (fdev_transpose _).symm))
    (h2.transpose.congr' (Eventually.of_forall fun x => by
      rw [he, Matrix.transpose_mul, Matrix.transpose_transpose]))
    (h1.transpose.congr' (Eventually.of_forall fun x => by
      rw [he, Matrix.transpose_mul, Matrix.transpose_transpose]))
    (h3.transpose.congr' (Eventually.of_forall fun x => by
      rw [he, chain_transpose, Matrix.transpose_transpose]))
  refine h.congr_left fun x => ?_
  rw [he, ip_transpose, ← rdiag_transpose, ip_transpose]

end LinearFlow
