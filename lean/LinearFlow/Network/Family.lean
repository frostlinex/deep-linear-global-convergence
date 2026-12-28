module

public import LinearFlow.Network.Critical
public import LinearFlow.Network.Smooth

/-!
# The countable family of functions for the network

The family `𝓗` for which Theorem B is applied consists of the entries of `gg i` and `ff j` for all
frames with rational constants. In the paper these are the entries of `P_i` and `S_j` in the charts of
Section 8.
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient
open scoped RealInnerProductSpace

noncomputable section
namespace LinearFlow

variable {d : ℕ → ℕ} {N p r : ℕ} (X : Matrix (Fin (d 0)) (Fin p) ℝ) (Y : Matrix (Fin (d N)) (Fin p) ℝ)

/-- An entry of `gg i` in the frame with the constants `C`, `ι`. -/
def ggFun (C : Matrix (Fin r) (Fin (d N)) ℝ) (ι : Matrix (Fin p) (Fin r) ℝ) (i : ℕ) (u : Fin (d i))
    (v : Fin (d N)) : LocalFun (univ : Set (Point (nPar d N))) where
  dom := frameDom X C ι
  isOpen_dom := isOpen_frameDom C ι
  dom_subset := subset_univ _
  toFun W := gg X N Y (fac W) (kapW X C ι W) i u v
  contDiffOn := (polyClosed_contDiffOn _).mat_gg kapW_contDiffOn i u v

/-- An entry of `ff j` in the frame with the constants `C`, `ι`. -/
def ffFun (C : Matrix (Fin r) (Fin (d N)) ℝ) (ι : Matrix (Fin p) (Fin r) ℝ) (j : ℕ) (u : Fin (d j))
    (v : Fin (d 0)) : LocalFun (univ : Set (Point (nPar d N))) where
  dom := frameDom X C ι
  isOpen_dom := isOpen_frameDom C ι
  dom_subset := subset_univ _
  toFun W := ff X N Y (fac W) (kapW X C ι W) j u v
  contDiffOn := (polyClosed_contDiffOn _).mat_ff kapW_contDiffOn j u v

/-- The family `𝓗`. -/
def netFamily : Set (LocalFun (univ : Set (Point (nPar d N)))) :=
  {h | ∃ (r : ℕ) (C : Fin r → Fin (d N) → ℚ) (ι : Fin p → Fin r → ℚ) (i : ℕ) (u : Fin (d i))
    (v : Fin (d N)), h = ggFun X Y (ratM (Matrix.of C)) (ratM (Matrix.of ι)) i u v} ∪
  {h | ∃ (r : ℕ) (C : Fin r → Fin (d N) → ℚ) (ι : Fin p → Fin r → ℚ) (j : ℕ) (u : Fin (d j))
    (v : Fin (d 0)), h = ffFun X Y (ratM (Matrix.of C)) (ratM (Matrix.of ι)) j u v}

theorem countable_netFamily : (netFamily X Y).Countable := by
  refine Set.Countable.union ?_ ?_
  · simp only [Set.ofPred_exists]
    exact countable_iUnion fun r => countable_iUnion fun C => countable_iUnion fun ι =>
      countable_iUnion fun i => countable_iUnion fun u => countable_iUnion fun v => by
        simp
  · simp only [Set.ofPred_exists]
    exact countable_iUnion fun r => countable_iUnion fun C => countable_iUnion fun ι =>
      countable_iUnion fun i => countable_iUnion fun u => countable_iUnion fun v => by
        simp

variable {X Y}

/-! ### Derivatives in frame directions -/

theorem pre_congr {A A' : Chain d} {i : ℕ} (h : ∀ j < i, A j = A' j) : pre X A i = pre X A' i := by
  rw [pre, pre, seg_congr (fun j _ hj => h j hj) (Nat.zero_le i)]

theorem suf_congr {A A' : Chain d} {i : ℕ} (hi : i ≤ N) (h : ∀ j < N, A j = A' j) :
    suf N A i = suf N A' i := seg_congr (fun j _ hj => h j hj) hi

theorem prj_congr {A A' : Chain d} {κ : Matrix (Fin p) (Fin (d N)) ℝ} {i : ℕ} (hi : i ≤ N)
    (h : ∀ j < N, A j = A' j) : prj X N A κ i = prj X N A' κ i := by
  rw [prj, prj, pre_congr fun j hj => h j (hj.trans_le hi), suf_congr hi h]

theorem gg_congr {A A' : Chain d} {κ : Matrix (Fin p) (Fin (d N)) ℝ} {i : ℕ} (hi : i ≤ N)
    (h : ∀ j < N, A j = A' j) : gg X N Y A κ i = gg X N Y A' κ i := by
  rw [gg, gg, rpre, rpre, rtar, rtar, prj_congr hi h, prj_congr le_rfl h,
    pre_congr fun j hj => h j (hj.trans_le hi), pre_congr h]

theorem ff_congr {A A' : Chain d} {κ : Matrix (Fin p) (Fin (d N)) ℝ} {i : ℕ} (hi : i ≤ N)
    (h : ∀ j < N, A j = A' j) : ff X N Y A κ i = ff X N Y A' κ i := by
  rw [ff, ff, rsuf, rsuf, rtar, rtar, prj_congr hi h, prj_congr (Nat.zero_le N) h, suf_congr hi h,
    pre_congr h]

variable {C : Matrix (Fin r) (Fin (d N)) ℝ} {ι : Matrix (Fin p) (Fin r) ℝ} {W : Point (nPar d N)}

/-- The direction that changes the factor `A l` by `p (l+1) * B * p l`. -/
def frameDir (X : Matrix (Fin (d 0)) (Fin p) ℝ) (C : Matrix (Fin r) (Fin (d N)) ℝ)
    (ι : Matrix (Fin p) (Fin r) ℝ) (l : ℕ) (B : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ)
    (W : Point (nPar d N)) : Point (nPar d N) :=
  vec N (one l (prj X N (fac W) (kapW X C ι W) (l + 1) * B * prj X N (fac W) (kapW X C ι W) l))

theorem fac_frameLine (l : ℕ) (B : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) (a : ℝ) :
    ∀ j < N, fac (W + a • frameDir X C ι l B W) j = bump X N (fac W) (kapW X C ι W) l (a • B) j := by
  intro j hj
  rw [frameDir, fac_add_smul _ _ _ hj, smul_one, bump, Matrix.mul_smul, Matrix.smul_mul]

/-- The frame does not change along the line. -/
theorem kapW_frameLine (hW : W ∈ frameDom X C ι) {l : ℕ} (hl : l < N)
    (B : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) (a : ℝ) :
    kapW X C ι (W + a • frameDir X C ι l B W) = kapW X C ι W := by
  have h1 : pre X (fac (W + a • frameDir X C ι l B W)) N =
      pre X (bump X N (fac W) (kapW X C ι W) l (a • B)) N := pre_congr (fac_frameLine l B a)
  rw [kapW, h1]
  exact (kap_congr hW (kap_mul_pre_bump (a • B) (kapW_idem hW) hl)).2

/-- The derivative of a function that is affine on a line. -/
theorem fderiv_of_affine {n : ℕ} {f : Point n → ℝ} {W ξ : Point n} (hf : DifferentiableAt ℝ f W) {c : ℝ}
    (h : ∀ a : ℝ, f (W + a • ξ) = f W + a * c) : fderiv ℝ f W ξ = c := by
  have hline : HasDerivAt (fun a : ℝ => W + a • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const ξ).const_add W
  have h1 : HasDerivAt (fun a : ℝ => f (W + a • ξ)) (fderiv ℝ f W ξ) 0 := by
    have e : HasFDerivAt f (fderiv ℝ f W) (W + (0:ℝ) • ξ) := by
      rw [zero_smul, add_zero]; exact hf.hasFDerivAt
    exact e.comp_hasDerivAt (0:ℝ) hline
  have h2 : HasDerivAt (fun a : ℝ => f W + a * c) c 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const c).const_add (f W)
  exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall h))

theorem LocalFun.differentiableAt {n : ℕ} {O : Set (Point n)} (h : LocalFun O) {W : Point n}
    (hW : W ∈ h.dom) : DifferentiableAt ℝ h.toFun W :=
  (h.contDiffOn.contDiffAt (h.isOpen_dom.mem_nhds hW)).differentiableAt (by simp)

theorem fderiv_ggFun_succ (hW : W ∈ frameDom X C ι) {l : ℕ} (hl : l < N)
    (B : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) (u : Fin (d (l + 1))) (v : Fin (d N)) :
    fderiv ℝ (ggFun X Y C ι (l + 1) u v).toFun W (frameDir X C ι l B W) =
      (prj X N (fac W) (kapW X C ι W) (l + 1) * B * gg X N Y (fac W) (kapW X C ι W) l) u v := by
  refine fderiv_of_affine ((ggFun X Y C ι (l + 1) u v).differentiableAt hW) fun a => ?_
  show gg X N Y (fac (W + a • frameDir X C ι l B W)) (kapW X C ι (W + a • frameDir X C ι l B W)) (l + 1) u v =
    gg X N Y (fac W) (kapW X C ι W) (l + 1) u v + _
  rw [kapW_frameLine hW hl, gg_congr hl (fac_frameLine l B a), gg_bump_succ _ (kapW_idem hW) hl,
    Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem fderiv_ggFun_of_le (hW : W ∈ frameDom X C ι) {l i : ℕ} (hl : l < N) (hi : i ≤ l)
    (B : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) (u : Fin (d i)) (v : Fin (d N)) :
    fderiv ℝ (ggFun X Y C ι i u v).toFun W (frameDir X C ι l B W) = 0 := by
  refine fderiv_of_affine ((ggFun X Y C ι i u v).differentiableAt hW) fun a => ?_
  show gg X N Y (fac (W + a • frameDir X C ι l B W)) (kapW X C ι (W + a • frameDir X C ι l B W)) i u v =
    gg X N Y (fac W) (kapW X C ι W) i u v + _
  rw [kapW_frameLine hW hl, gg_congr (hi.trans hl.le) (fac_frameLine l B a),
    gg_bump_of_le _ (kapW_idem hW) hl hi, mul_zero, add_zero]

theorem fderiv_ffFun_self (hW : W ∈ frameDom X C ι) {l : ℕ} (hl : l < N)
    (B : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) (u : Fin (d l)) (v : Fin (d 0)) :
    fderiv ℝ (ffFun X Y C ι l u v).toFun W (frameDir X C ι l B W) =
      ((prj X N (fac W) (kapW X C ι W) l)ᵀ * Bᵀ * ff X N Y (fac W) (kapW X C ι W) (l + 1)) u v := by
  refine fderiv_of_affine ((ffFun X Y C ι l u v).differentiableAt hW) fun a => ?_
  show ff X N Y (fac (W + a • frameDir X C ι l B W)) (kapW X C ι (W + a • frameDir X C ι l B W)) l u v =
    ff X N Y (fac W) (kapW X C ι W) l u v + _
  rw [kapW_frameLine hW hl, ff_congr hl.le (fac_frameLine l B a), ff_bump_self _ (kapW_idem hW) hl,
    Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem fderiv_ffFun_of_lt (hW : W ∈ frameDom X C ι) {l j : ℕ} (hl : l < N) (hj : l < j) (hjN : j ≤ N)
    (B : Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) (u : Fin (d j)) (v : Fin (d 0)) :
    fderiv ℝ (ffFun X Y C ι j u v).toFun W (frameDir X C ι l B W) = 0 := by
  refine fderiv_of_affine ((ffFun X Y C ι j u v).differentiableAt hW) fun a => ?_
  show ff X N Y (fac (W + a • frameDir X C ι l B W)) (kapW X C ι (W + a • frameDir X C ι l B W)) j u v =
    ff X N Y (fac W) (kapW X C ι W) j u v + _
  rw [kapW_frameLine hW hl, ff_congr hjN (fac_frameLine l B a), ff_bump_of_lt _ (kapW_idem hW) hl hj hjN,
    mul_zero, add_zero]

end LinearFlow
