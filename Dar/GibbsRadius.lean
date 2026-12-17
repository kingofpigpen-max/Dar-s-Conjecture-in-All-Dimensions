module

public import Dar.GibbsData

@[expose] public section

/-!
# Almost everywhere convergence at a prescribed direction

For each fixed direction the random perturbation samples a set of
full volume with probability one. This statement holds separately
at every direction, including atoms of the surface area measure.
-/

open Set MeasureTheory Filter Metric Topology
open scoped RealInnerProductSpace NNReal

namespace Dar.Gibbs
open Competitor

namespace Potential

variable {n : ℕ} {F : E n → ℝ} {x y u : E n} {h : ℝ} (H : Potential F)
include H

theorem gradient_onto : Function.Surjective (gradient F) := by
  obtain ⟨c,hc,hg⟩ := H.growth
  intro v
  obtain ⟨y,hy⟩ := exists_minimizer H.diff.continuous hc hg v
  have hm : IsLocalMin (fun x => F x-⟪v,x⟫) y := Eventually.of_forall hy
  have hd : HasFDerivAt (fun z => F z-⟪v,z⟫) (fderiv ℝ F y-innerSL ℝ v) y :=
    (H.diff y).hasFDerivAt.fun_sub (innerSL ℝ v).hasFDerivAt
  have hz := hd.fderiv.symm.trans hm.fderiv_eq_zero
  refine ⟨y,HasGradientAt.gradient ?_⟩
  apply hasGradientAt_iff_hasFDerivAt.mpr
  rw [show InnerProductSpace.toDual ℝ (E n) v = fderiv ℝ F y from (sub_eq_zero.mp hz).symm]
  exact (H.diff y).hasFDerivAt

variable [NeZero n]

theorem ae_radius (hh : 0 < h) (u : U n) {P : E n → Prop}
    (hm : MeasurableSet {x | P x}) (hp : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ p ∂noiseMeasure n, P (radiusMap F h p u.val) := by
  have hm' : MeasurableSet {p : ℝ × E n | P (radiusMap F h p u.val)} :=
    hm.preimage ((H.radiusMap_joint hh).continuous.comp (continuous_id.prodMk
      (continuous_const (y:=u.val)))).measurable
  unfold noiseMeasure
  apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  rw [← Measure.prod_restrict,Measure.ae_prod_iff_ae_ae hm']
  refine Eventually.of_forall fun t => ?_
  obtain ⟨y,hy⟩ := H.gradient_onto (t • u.val)
  simpa only [flow,Function.comp_apply,hy,radiusMap] using H.ae_flow hh y hp

end Potential
end Dar.Gibbs
