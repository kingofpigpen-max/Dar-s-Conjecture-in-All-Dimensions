module

public import Dar.EllipsoidRadius
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-!
# Ellipsoid displacements on the unit sphere

The differential is a positive form. The support point map of an
ellipsoid with interior is Lipschitz on the whole unit sphere.
-/

open MeasureTheory Metric Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary.Ellipsoid
open Competitor ContinuousLinearMap

variable {n : ℕ} {T : E n →L[ℝ] E n} {u : U n} {x y : E n}


theorem unitDeriv_positive (hx : x ≠ 0) : (unitDeriv x).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  constructor
  · intro v w
    change ⟪unitDeriv x v,w⟫ = ⟪v,unitDeriv x w⟫
    rw [unitDeriv_apply,unitDeriv_apply,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm x v]
    ring
  · intro v
    rw [unitDeriv_apply,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,sub_nonneg]
    have hx' := norm_pos_iff.mpr hx
    have h := sq_le_sq.mpr (abs_real_inner_le_norm x v |>.trans (le_abs_self _))
    rw [mul_pow] at h
    field_simp
    nlinarith

theorem radius_positive (h : T x ≠ 0) : (radius T x).IsPositive :=
  (unitDeriv_positive h).adjoint_conj T

theorem point_lipschitz (h : Function.Injective T) :
    ∃ c, LipschitzOnWith c (point T) (U n) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_sphere _ _)
  intro x hx
  have he : T x ≠ 0 := by
    rw [← map_zero T]
    exact h.ne (ne_zero_of_mem_unit_sphere (⟨x,hx⟩ : U n))
  have hf : ContDiffAt ℝ 1 (point T) x := by
    have hg : ContDiffAt ℝ 1 (fun y => ‖T y‖) x := T.contDiff.contDiffAt.norm ℝ he
    exact (adjoint T).contDiff.contDiffAt.comp x
      ((hg.inv (norm_ne_zero_iff.mpr he)).smul T.contDiff.contDiffAt)
  obtain ⟨c,S,hs,hl⟩ := hf.exists_lipschitzOnWith
  exact ⟨c,S,mem_nhdsWithin_of_mem_nhds hs,hl⟩

end Dar.Boundary.Ellipsoid
