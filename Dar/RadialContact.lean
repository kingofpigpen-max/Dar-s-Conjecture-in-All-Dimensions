module

public import Dar.GaussEnergy
public import Dar.ConeRadial
public import Dar.RollingNormal

@[expose] public section

/-!
# Radial parametrization of the normal on a parallel body

The normal is unique at every boundary point. In radial coordinates
it is continuous, since the projection residual is Lipschitz.
-/

open MeasureTheory Set Metric ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary
open Competitor Vanishing

variable {n : ℕ} [NeZero n] {K : ConvexBody (E n)}

theorem radial_normal (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hb : ∃ (s : ℝ) (Y : ConvexBody (E n)), 0 < s ∧ K = Y + s • unitBall n) :
    ∃ N : C(U n,U n), IsRadialGauss (K : Set (E n)) N := by
  have hc : Continuous (fun v : U n => radial K v.val) :=
    continuous_iff_continuousAt.mpr fun v =>
      (radial_continuousAt hi (ne_zero_of_mem_unit_sphere v)).comp
        continuous_subtype_val.continuousAt
  have hN : Continuous (fun v : U n => normal K (radial K v.val)) := by
    obtain ⟨s,Y,hs,rfl⟩ := hb
    apply continuous_induced_rng.mpr
    exact ((rollingNormal_lipschitz Y s).continuous.comp hc).congr fun v =>
      rollingNormal_on_frontier hs ⟨0,hi⟩
        (radial_mem_frontier hi (ne_zero_of_mem_unit_sphere v))
  refine ⟨⟨_,hN⟩,?_⟩
  intro v u r hr hm hu
  have h : (u,r • v.val) ∈ bundle K := by
    refine ⟨hm,le_antisymm (K.inner_le_innerSupportFun _ hm) ?_⟩
    apply innerSupportFun_le_iff.mpr
    intro z hz
    change ⟪z,u.val⟫ ≤ ⟪r • v.val,u.val⟫
    rw [real_inner_comm u.val z,real_inner_comm u.val (r • v.val)]
    exact sub_nonpos.mp ((inner_sub_right _ _ _).symm.le.trans (hu z hz))
  change normal K (radial K v.val) = u
  rw [← radial_smul K _ hr,radial_fixed hi (mem_bundle_iff.mp h).mem_frontier]
  exact normal_eq_of_bundle ⟨0,hi⟩ hb h

end Dar.Boundary
