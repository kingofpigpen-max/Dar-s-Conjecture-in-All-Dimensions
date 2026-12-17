module

public import Dar.SummandOrder
public import Dar.PlanarSummand

@[expose] public section

/-!
# Curvature comparison under outer parallel expansion

The normal measure of a summand is dominated by that of the sum.
Hence a common reference measure for the enlarged sum suffices for
the original sum as well. The order in the exterior degrees follows
from the summand inequality and independence of the parallel core.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Dar.Boundary
open Competitor

variable {n k : ℕ} [NeZero n] {K L A B Z : ConvexBody (E n)} {s t d : ℝ}
open Convex

private theorem normal_mono {j : ℕ} (K L : ConvexBody (E (j+1))) :
    areaMeasure j K ≤ areaMeasure j (K+L) := by
  let F (I : Finset (Fin j)) := fun i => if i ∈ I then K+L else K
  have hm (I : Finset (Fin j)) :
      mixedSurfaceAreaMeasure (fun _ => K) ≤ mixedSurfaceAreaMeasure (F I) := by
    induction I using Finset.induction_on with
    | empty => simp [F]
    | @insert i I hi ih =>
      have he : F (insert i I) = Function.update (F I) i (K+L) := by
        funext u
        by_cases h : u = i <;> simp [F,h,hi]
      have hk : Function.update (F I) i K = F I := by
        rw [← show F I i = K by simp [F,hi],Function.update_eq_self]
      rw [he,mixedSurfaceAreaMeasure_update_add,hk]
      exact Measure.le_add_right ih
  rw [areaMeasure_eq_mixedSurfaceAreaMeasure,areaMeasure_eq_mixedSurfaceAreaMeasure]
  simpa [F] using hm Finset.univ

theorem joint_mono (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (L : ConvexBody (E n)) : (joint K).map Prod.fst ≤ (joint (K+L)).map Prod.fst := by
  rw [joint_fst hn hi,joint_fst hn (Ellipsoid.full_add hi L)]
  cases n with
  | zero => omega
  | succ j => exact normal_mono K L

theorem parallel_order (hn : 2 ≤ n) (hk : k ≤ n)
    (hi : (interior (K : Set (E n))).Nonempty) (hs : 0 < s)
    (he : K = A+s • unitBall n) (hd : 0 < d)
    {η : Measure (U n)} [IsFiniteMeasure η]
    (hZ : (joint (K+d • unitBall n)).map Prod.fst ≪ η)
    {X H : U n → CurvatureOp n k}
    (hx : CurvatureDensity η K A k X)
    (hh : CurvatureDensity η (K+d • unitBall n) K k H) :
    ∀ᵐ u ∂η, ∀ x : Blade n k, ⟪X u x,x⟫ ≤ ⟪H u x,x⟫ := by
  have hj := Ellipsoid.full_add hi (d • unitBall n)
  have hK := (Measure.absolutelyContinuous_of_le (joint_mono hn hi _)).trans hZ
  apply curvature_density_order hn hi hj hK hZ hx hh
  intro f hf hp v
  have hb : (interior (↑(d • unitBall n) : Set (E n))).Nonempty := by
    rw [coe_smul,interior_smul₀ hd.ne']
    exact ⟨_,0,zero_mem_interior_unitBall n,rfl⟩
  have h := summand_curvatureValue hn hk hi hs he hb hf hp v
  have he' : K+d • unitBall n = (A+d • unitBall n)+s • unitBall n := by rw [he,add_right_comm]
  rw [curvatureValue_core hj hd.le hs he'] at h
  refine h.trans_eq ?_
  conv_rhs => arg 2; rw [he]
  exact (curvatureValue_core hj hs.le hd (by rw [←he]) f v).symm

end Dar.Boundary
