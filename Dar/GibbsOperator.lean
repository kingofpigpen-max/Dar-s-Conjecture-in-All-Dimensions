module

public import Dar.GibbsParameters
public import Dar.GibbsField
public import Dar.GibbsOverlap

@[expose] public section

/-!
# A continuous kernel for the averaged normal field

After changing variables from the transverse displacement to the
point of evaluation, the form enters the integral through a linear
operator continuous in the parameters, the normal and the point.
-/

open Module Set Filter Topology Metric MeasureTheory InnerProductSpace TauCeti
open scoped ContDiff RealInnerProductSpace

namespace Dar.Gibbs
open Competitor Boundary Vanishing

noncomputable section
variable {n k : ℕ} {I : Type} [TopologicalSpace I] [FirstCountableTopology I]
  {F : I → E n → ℝ} {c h : ℝ}

abbrev Coform (n k : ℕ) := E n [⋀^Fin k]→L[ℝ] ℝ

def displace (V : E n → ℝ) (h : ℝ) (u x : E n) : E n :=
  (axis V h u).inverse (x-center V h u)

def pullKernel (V : E n → ℝ) (h : ℝ) (k : ℕ) (u : U n) (t : ℝ) (x : E n) :
    Coform n k →L[ℝ] Blade n k :=
  let z := displace V h (t • u.val) x
  let D := fderiv ℝ (radiusMap V h (t,z) ∘ NormedSpace.normalize) u.val
  let L := (alternatingFormEquiv (E n) k).symm.toLinearMap.toContinuousLinearMap
  ((axis V h (t • u.val)).det⁻¹ * ζ n z) •
    (L.comp (ContinuousAlternatingMap.compContinuousLinearMapCLM D))

namespace Parameter
variable [NeZero n] (P : Parameter F c) (H : ∀ i, Potential (F i)) (hh : 0 < h)

include P H hh

set_option maxHeartbeats 400000 in
theorem continuous_displace :
    Continuous (fun p : I × E n × E n => displace (F p.1) h p.2.1 p.2.2) := by
  have hi : Continuous (fun p : I × E n => (axis (F p.1) h p.2).inverse) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (((H p.1).axis_inv hh p.2).contDiffAt_map_inverse (n:=1)).continuousAt.comp
      (f:=fun z : I × E n => axis (F z.1) h z.2) (P.varying_axis hh).value.continuousAt
  let g := fun p : I × E n × E n => (p.1,p.2.1)
  have hg : Continuous g := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hx : Continuous (fun p : I × E n × E n => p.2.2) := by fun_prop
  have hu := (P.varying_center hh).value.comp hg
  have ht := (hi.comp hg).clm_apply (hx.sub hu)
  exact ht

omit H in
theorem continuous_T_deriv :
    Continuous (fun p : I × E n × E n => fderiv ℝ (T (F p.1) h p.2.2) p.2.1) := by
  let g := fun p : I × E n × E n => (p.1,p.2.1)
  have hg : Continuous g := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hc := P.varying_center hh
  have ha := P.varying_axis hh
  apply continuous_clm_apply.mpr
  intro v
  apply (((hc.deriv.comp hg).clm_apply (continuous_const (y:=v))).add
    (((ha.deriv.comp hg).clm_apply (continuous_const (y:=v))).clm_apply
      (continuous_snd.comp continuous_snd))).congr
  intro p
  have hd := (hc.diff p.1 p.2.1).hasFDerivAt.fun_add
    ((ha.diff p.1 p.2.1).hasFDerivAt.clm_apply (hasFDerivAt_const p.2.2 p.2.1))
  unfold T
  rw [hd.fderiv]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,_root_.zero_apply,map_zero,zero_add]
  rfl

theorem continuous_radius_deriv :
    Continuous (fun p : I × U n × ℝ × E n =>
      fderiv ℝ (radiusMap (F p.1) h (p.2.2.1,p.2.2.2) ∘ NormedSpace.normalize) p.2.1.val) := by
  let g := fun p : I × U n × ℝ × E n => (p.1,p.2.2.1 • p.2.1.val,p.2.2.2)
  have hg : Continuous g := by unfold g; fun_prop
  have hn : Continuous (fun u : U n => fderiv ℝ NormedSpace.normalize u.val) :=
    continuous_iff_continuousAt.mpr fun u =>
      ((smooth_normalize u).continuousAt_fderiv (by simp)).comp continuous_subtype_val.continuousAt
  apply continuous_clm_apply.mpr
  intro v
  have ht : Continuous (fun p : I × U n × ℝ × E n => p.2.2.1) := by fun_prop
  exact (ht.smul (((P.continuous_T_deriv hh).comp hg).clm_apply
    ((hn.comp (continuous_fst.comp continuous_snd)).clm_apply (continuous_const (y:=v))))).congr
      fun p => ((H p.1).radiusMap_deriv hh (p.2.2.1,p.2.2.2) p.2.1 v).symm

set_option maxHeartbeats 800000 in
theorem continuous_kernel (k : ℕ) :
    Continuous (fun p : I × U n × ℝ × E n =>
      pullKernel (F p.1) h k p.2.1 p.2.2.1 p.2.2.2) := by
  let g := fun p : I × U n × ℝ × E n => (p.1,p.2.2.1 • p.2.1.val)
  have hg : Continuous g := by unfold g; fun_prop
  let d := fun p : I × U n × ℝ × E n => displace (F p.1) h (p.2.2.1 • p.2.1.val) p.2.2.2
  have hd : Continuous d := (P.continuous_displace H hh).comp
    (f:=fun p : I × U n × ℝ × E n => (p.1,p.2.2.1 • p.2.1.val,p.2.2.2)) (by fun_prop)
  have hi := ContinuousLinearMap.continuous_det.comp ((P.varying_axis hh).value.comp hg)
  have hdet := hi.inv₀ fun p => (det_pos ((H p.1).axis_pos hh (g p).2)
    ((H p.1).axis_inv hh (g p).2)).ne'
  have hD := (P.continuous_radius_deriv H hh).comp
    (f:=fun p : I × U n × ℝ × E n => (p.1,p.2.1,p.2.2.1,d p)) (by fun_prop)
  apply continuous_clm_apply.mpr
  intro v
  apply (hdet.mul ((ζ_continuous n).comp hd)).smul
  apply (alternatingFormEquiv (E n) k).symm.toLinearMap.continuous_of_finiteDimensional.comp
  exact continuous_iff_continuousAt.mpr fun p =>
    (ContinuousAlternatingMap.hasStrictFDerivAt_compContinuousLinearMap _).continuousAt.comp
      ((continuous_const (y:=v)).prodMk hD).continuousAt

end Parameter
end
end Dar.Gibbs
