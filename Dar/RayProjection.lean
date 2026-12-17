module

public import Dar.RayExtension
public import Dar.RayForm

@[expose] public section

/-!
# Differentiation along a ray

At a boundary point x the derivative of the radial projection is
projection onto the tangent hyperplane parallel to x. At t x it
acquires the additional factor 1/t.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}

variable (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
  (he : K = Y+s • unitBall n) (hx : x ∈ frontier (K : Set (E n))) (ht : 0 < t)

omit [NeZero n] in
include hi hx ht in
theorem gauge_ray : gauge (K : Set (E n)) (t • x) = t := by
  rw [gauge_smul_of_nonneg ht.le,
    (gauge_eq_one_iff_mem_frontier K.convex (mem_interior_iff_mem_nhds.mp hi)).mpr hx,
    smul_eq_mul,mul_one]

include hi hs he hx ht in
theorem ray_derivative :
    DifferentiableAt ℝ (Boundary.radial K) (t • x) ∧ ∀ z : E n,
      fderiv ℝ (Boundary.radial K) (t • x) z =
        t⁻¹ • (z - (⟪(normal K x).val,z⟫ / ⟪(normal K x).val,x⟫) • x) := by
  have hn : t • x ≠ 0 := smul_ne_zero ht.ne' (fun h => hx.2 (h.symm ▸ hi))
  have hg := hasFDerivAt_gauge_parallel hi hs he hn
  have hr : DifferentiableAt ℝ (Boundary.radial K) (t • x) :=
    (hg.differentiableAt.inv (radial_gauge_pos hi hn).ne').smul differentiableAt_id
  refine ⟨hr,fun z => ?_⟩
  have hI : HasFDerivAt id
      (gauge (K : Set (E n)) (t • x) • fderiv ℝ (Boundary.radial K) (t • x) +
        (coneCovector K (t • x)).smulRight (Boundary.radial K (t • x))) (t • x) := by
    apply (hg.fun_smul hr.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hn] with b hb using (gauge_radial hi hb).symm
  have hv := DFunLike.congr_fun (hI.unique (hasFDerivAt_id _)) z
  rw [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply,gauge_ray hi hx ht,coneCovector,radial_smul K x ht,
    radial_fixed hi hx,_root_.smul_apply,smul_eq_mul,innerSL_apply_apply,
    ← div_eq_inv_mul] at hv
  rw [← eq_sub_of_add_eq hv,inv_smul_smul₀ ht.ne']

variable [Fact (finrank ℝ (E n) = n-1+1)] {A : Opens (U n)}

omit [NeZero n] in
theorem pull_eval (a : A) (η : closedForms (𝓡 (n-1)) A k) {u : U n} (hu : u ∈ A)
    (w : Fin k → E n) : pull a η u.val w = ⟪normalVector η u, ιMulti ℝ k w⟫ := by
  have h : Nonempty A := ⟨a⟩
  have he : project a =ᶠ[𝓝 u.val] project (Classical.choice h) :=
    project_restrict (m:=n-1) le_rfl a (Classical.choice h) hu
  have hv : pull a η u.val = pull (Classical.choice h) η u.val :=
    he.mpullback_eq (I := 𝓘(ℝ,E n)) (η.val : RoughForm (𝓡 (n-1)) A ℝ k)
  rw [hv,normalVector,dite_eq_left h,inner_alternatingFormEquiv_symm_ιMulti]

end
end Dar.Boundary.Smoothing
