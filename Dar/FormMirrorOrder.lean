module

public import Dar.FormMirrorMatrix

@[expose] public section

/-!
# Terms of order zero

A bound by the product of the undifferentiated norms suffices.
No regularity of the input representatives is needed.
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

omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem abs_integral_le {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    {μ : Measure E} {u : E → U} {v : E → V} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    {C : ℝ} (hC : 0 ≤ C) {f : E → ℝ}
    (hf : ∀ᵐ x ∂μ, |f x| ≤ C * (‖u x‖ * ‖v x‖)) :
    |∫ x, f x ∂μ| ≤ C * ((eLpNorm u 2 μ).toReal * (eLpNorm v 2 μ).toReal) := by
  have h := norm_integral_le_of_norm_le ((hu.norm.integrable_mul hv.norm).const_mul C)
    (f := f) hf
  rw [Real.norm_eq_abs,integral_const_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have he := real_inner_le_norm (hv.norm.toLp _) (hu.norm.toLp _)
  rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm _ hv.aestronglyMeasurable,
    eLpNorm_norm _ hu.aestronglyMeasurable,mul_comm,L2.inner_def] at he
  refine le_trans (le_of_eq ?_) he
  apply integral_congr_ae
  filter_upwards [hu.norm.coeFn_toLp,hv.norm.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply,Pi.mul_apply,mul_comm]

def size (k : ℕ) : ℝ :=
  ‖restrictL (μ := volume) (Y := Form E k) P.s‖ * ‖averageL e k‖ * ‖doubleL e P.measurable k‖

theorem size_nn (k : ℕ) : 0 ≤ P.size k := by unfold size; positivity

theorem regular_bound (a : P.Data k) :
    (eLpNorm (regular e P.measurable φ hr a) 2 (volume.restrict P.s)).toReal ≤
      P.size k * ‖a‖ := by
  let J := TauCeti.normedBumpLp (p := 2) (F := Form E k) ENNReal.ofNat_ne_top
    (Kernel.rescale φ hr) volume
  let R := restrictL (μ := volume) (Y := Form E k) P.s
  let M := averageL e k
  let D := doubleL e P.measurable k
  have h : (R (regularL e P.measurable φ hr k a) : E → Form E k) =ᵐ[volume.restrict P.s]
      regular e P.measurable φ hr a :=
    (restrictLp_eq _ _).trans (ae_restrict_of_ae (regularL_eq e P.measurable φ hr a))
  rw [← eLpNorm_congr_ae h,← Lp.norm_def,size,mul_assoc,mul_assoc]
  refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (norm_nonneg _))
  have hj := J.le_of_opNorm_le (TauCeti.norm_normedBumpLp_le_one
    ENNReal.ofNat_ne_top (Kernel.rescale φ hr)) (D a)
  rw [one_mul] at hj
  exact hj.trans (D.le_opNorm a)

theorem order_zero {C : ℝ} (hC : 0 ≤ C) (a : P.Data k) (b : P.Data l)
    {f : E → ℝ} (hf : ∀ᵐ x ∂volume.restrict P.s,
      |f x| ≤ C * (‖regular e P.measurable φ hr a x‖ * ‖b x‖)) :
    |∫ x in P.s, f x| ≤ C * P.size k * ‖a‖ * ‖b‖ := by
  have hm := (memLp_congr_ae (ae_restrict_of_ae (regularL_eq e P.measurable φ hr a))).mp
    ((Lp.memLp (regularL e P.measurable φ hr k a)).restrict P.s)
  refine (abs_integral_le hm (Lp.memLp b) hC hf).trans ?_
  rw [← Lp.norm_def b,mul_assoc C,mul_assoc C]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (P.regular_bound φ hr a) (norm_nonneg _)) hC

end

end Dar.Forms.Halfspace.Patch
