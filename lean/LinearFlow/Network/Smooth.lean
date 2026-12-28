module

public import LinearFlow.Network.Loss

/-!
# The frame functions are rational functions of the parameters
-/

@[expose] public section


open Matrix Set Filter Topology WithLp
open DefinableGradient

noncomputable section
namespace LinearFlow

namespace PolyClosed

section
variable {n : ℕ} {P : (Point n → ℝ) → Prop}

theorem mat_kap (hP : PolyClosed P) {r q p : ℕ} {C : Matrix (Fin r) (Fin q) ℝ}
    {ι : Matrix (Fin p) (Fin r) ℝ} {T : Point n → Matrix (Fin q) (Fin p) ℝ} (hT : Mat P T)
    (hdet : P fun W => (C * T W * ι).det⁻¹) : Mat P fun W => kap C ι (T W) := by
  have h1 : Mat P fun W => C * T W * ι :=
    hP.mat_mul (hP.mat_mul (hP.mat_const C) hT) (hP.mat_const ι)
  have h2 : Mat P fun W => (C * T W * ι).adjugate := by
    intro i j
    simp only [Matrix.adjugate_apply]
    refine hP.det fun a b => ?_
    by_cases ha : a = j
    · subst ha; simp only [Matrix.updateRow_self]; exact hP.const _
    · simp only [Matrix.updateRow_ne ha]; exact h1 a b
  have h3 : Mat P fun W => (C * T W * ι)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact hP.mat_smul hdet h2
  exact hP.mat_mul (hP.mat_mul (hP.mat_const ι) h3) (hP.mat_const C)

end

variable {d : ℕ → ℕ} {N p : ℕ} {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d N)) (Fin p) ℝ}
  {P : (Point (nPar d N) → ℝ) → Prop} {κ : Point (nPar d N) → Matrix (Fin p) (Fin (d N)) ℝ}

theorem mat_prj (hP : PolyClosed P) (hκ : Mat P κ) (i : ℕ) :
    Mat P fun W => prj X N (fac W) (κ W) i :=
  hP.mat_sub (hP.mat_const 1) (hP.mat_mul (hP.mat_mul (hP.mat_pre i) hκ) (hP.mat_suf i))

theorem mat_rpre (hP : PolyClosed P) (hκ : Mat P κ) (i : ℕ) :
    Mat P fun W => rpre X N (fac W) (κ W) i := hP.mat_mul (hP.mat_prj hκ i) (hP.mat_pre i)

theorem mat_rsuf (hP : PolyClosed P) (hκ : Mat P κ) (i : ℕ) :
    Mat P fun W => rsuf X N (fac W) (κ W) i := hP.mat_mul (hP.mat_suf i) (hP.mat_prj hκ i)

theorem mat_rseg (hP : PolyClosed P) (hκ : Mat P κ) (k l : ℕ) :
    Mat P fun W => rseg X N (fac W) (κ W) k l :=
  hP.mat_mul (hP.mat_mul (hP.mat_prj hκ l) (hP.mat_seg k l)) (hP.mat_prj hκ k)

theorem mat_rtar (hP : PolyClosed P) (hκ : Mat P κ) : Mat P fun W => rtar X N Y (fac W) (κ W) :=
  hP.mat_sub (hP.mat_const Y) (hP.mat_mul (hP.mat_mul (hP.mat_pre N) hκ) (hP.mat_pre N))

theorem mat_gg (hP : PolyClosed P) (hκ : Mat P κ) (i : ℕ) :
    Mat P fun W => gg X N Y (fac W) (κ W) i :=
  hP.mat_mul (hP.mat_mul (hP.mat_rpre hκ i) (mat_transpose (hP.mat_rtar hκ))) (hP.mat_prj hκ N)

theorem mat_ff (hP : PolyClosed P) (hκ : Mat P κ) (i : ℕ) :
    Mat P fun W => ff X N Y (fac W) (κ W) i :=
  hP.mat_mul (hP.mat_mul (hP.mat_mul (mat_transpose (hP.mat_rsuf hκ i)) (hP.mat_rtar hκ))
    (hP.mat_const Xᵀ)) (mat_transpose (hP.mat_prj hκ 0))

end PolyClosed

theorem polyClosed_continuousAt {n : ℕ} (W : Point n) :
    PolyClosed fun f : Point n → ℝ => ContinuousAt f W where
  const _ := continuousAt_const
  coord k := (EuclideanSpace.proj k : Point n →L[ℝ] ℝ).continuous.continuousAt
  add hf hg := hf.add hg
  mul hf hg := hf.mul hg

theorem polyClosed_contDiffOn {n : ℕ} (s : Set (Point n)) :
    PolyClosed fun f : Point n → ℝ => ContDiffOn ℝ 1 f s where
  const _ := contDiffOn_const
  coord k := (EuclideanSpace.proj k : Point n →L[ℝ] ℝ).contDiff.contDiffOn
  add hf hg := hf.add hg
  mul hf hg := hf.mul hg

theorem polyClosed_continuous {n : ℕ} : PolyClosed fun f : Point n → ℝ => Continuous f where
  const _ := continuous_const
  coord k := (EuclideanSpace.proj k : Point n →L[ℝ] ℝ).continuous
  add hf hg := hf.add hg
  mul hf hg := hf.mul hg

variable {d : ℕ → ℕ} {N p r : ℕ} {X : Matrix (Fin (d 0)) (Fin p) ℝ} {Y : Matrix (Fin (d N)) (Fin p) ℝ}
  (C : Matrix (Fin r) (Fin (d N)) ℝ) (ι : Matrix (Fin p) (Fin r) ℝ)

/-- The domain on which the frame with the constants `C`, `ι` is defined. -/
def frameDom (X : Matrix (Fin (d 0)) (Fin p) ℝ) (C : Matrix (Fin r) (Fin (d N)) ℝ)
    (ι : Matrix (Fin p) (Fin r) ℝ) : Set (Point (nPar d N)) :=
  {W | (C * pre X (fac W) N * ι).det ≠ 0}

theorem continuous_frameDet : Continuous fun W : Point (nPar d N) => (C * pre X (fac W) N * ι).det :=
  polyClosed_continuous.det (polyClosed_continuous.mat_mul (polyClosed_continuous.mat_mul
    (polyClosed_continuous.mat_const C) (polyClosed_continuous.mat_pre N)) (polyClosed_continuous.mat_const ι))

theorem isOpen_frameDom : IsOpen (frameDom X C ι) :=
  isOpen_ne_fun (continuous_frameDet C ι) continuous_const

/-- The frame as a function of the parameters. -/
def kapW (X : Matrix (Fin (d 0)) (Fin p) ℝ) (C : Matrix (Fin r) (Fin (d N)) ℝ)
    (ι : Matrix (Fin p) (Fin r) ℝ) (W : Point (nPar d N)) : Matrix (Fin p) (Fin (d N)) ℝ :=
  kap C ι (pre X (fac W) N)

variable {C ι}

theorem kapW_continuousAt {W : Point (nPar d N)} (hW : W ∈ frameDom X C ι) :
    PolyClosed.Mat (fun f => ContinuousAt f W) (kapW X C ι) :=
  (polyClosed_continuousAt W).mat_kap ((polyClosed_continuousAt W).mat_pre N)
    ((continuous_frameDet C ι).continuousAt.inv₀ hW)

theorem kapW_contDiffOn :
    PolyClosed.Mat (fun f => ContDiffOn ℝ 1 f (frameDom X C ι)) (kapW X C ι) := by
  have hP := polyClosed_contDiffOn (frameDom X C ι)
  refine hP.mat_kap (hP.mat_pre N) (ContDiffOn.inv ?_ fun W hW => hW)
  exact hP.det (hP.mat_mul (hP.mat_mul (hP.mat_const C) (hP.mat_pre N)) (hP.mat_const ι))

theorem kapW_idem {W : Point (nPar d N)} (hW : W ∈ frameDom X C ι) :
    kapW X C ι W * pre X (fac W) N * kapW X C ι W = kapW X C ι W := kap_mul_kap hW

end LinearFlow
