module

public import Dar.FormMirrorData
public import Dar.FormLpMollify

@[expose] public section

/-!
# Differentiating the regularized coordinates

The scalar smoothing of each coordinate represents exactly
the corresponding coordinate of the regularized form, including
its first derivative.
-/

open Module Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace NNReal ContDiff

namespace Dar.Forms.Halfspace.Patch

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {e : E} (P : Patch e) {k l : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  (F : Frame (pullCLM (reflectionMap e) k) ι)
  (G : Frame (pullCLM (reflectionMap e) l) κ)
  (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : 0 < r)

theorem mollify_coord (i : ι) (a : P.Data k) (x : E) :
    F.coord i (Kernel.mollify volume φ hr (doubleL e P.measurable k a) x) =
      Kernel.mollify volume φ hr (P.coeff F i a) x := by
  let b := Kernel.rescale φ hr
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := Form E k)
  have he : (doubleL e P.measurable k a : E → Form E k) =ᵐ[volume] P.doubled a :=
    doubleL_eq e P.measurable a
  have hs : HasCompactSupport (b.normed volume) := b.hasCompactSupport_normed
  have hi := hs.convolutionExists_left L
    (show ContDiff ℝ 1 (b.normed volume) from b.contDiff_normed).continuous ((P.doubled_mem a).locallyIntegrable (by norm_num)) x
  unfold Kernel.mollify
  rw [convolution_congr L EventuallyEq.rfl he,convolution_def,convolution_def,
    ← (F.coord i).integral_comp_comm hi.integrable]
  exact integral_congr_ae (Eventually.of_forall fun y => (F.coord i).map_smul _ _)

theorem smooth_coord (i : ι) (a : P.Data k) :
    smooth e (F.sign i) φ hr (P.coeff F i a) =
      (F.coord i) ∘ regular e P.measurable φ hr a := by
  funext x
  let b := Kernel.mollify volume φ hr (doubleL e P.measurable k a)
  change (2:ℝ)⁻¹ * (_ + F.sign i * _) =
    F.coord i ((2:ℝ)⁻¹ • (b x + pullCLM (reflectionMap e) k (b (mirror e x))))
  rw [map_smul,map_add,F.parity,smul_eq_mul]
  unfold b
  rw [P.mollify_coord F φ hr,P.mollify_coord F φ hr]
  rfl

theorem diff_coord (i : ι) (a : P.Data k) (x v : E) :
    fderiv ℝ (smooth e (F.sign i) φ hr (P.coeff F i a)) x v =
      F.coord i (fderiv ℝ (regular e P.measurable φ hr a) x v) := by
  have h := (regular_smooth e P.measurable φ hr a).differentiable (by simp) x
  rw [P.smooth_coord F φ hr,((F.coord i).hasFDerivAt.comp x h.hasFDerivAt).fderiv]
  rfl

end

end Dar.Forms.Halfspace.Patch
