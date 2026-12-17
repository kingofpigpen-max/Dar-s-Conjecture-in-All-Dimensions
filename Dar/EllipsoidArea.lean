module

public import Dar.EllipsoidTrace
public import Dar.SummandChange

@[expose] public section

/-!
# The area polynomial tested by a continuous function

Addition of an ellipsoid detects the traces of all exterior curvature
operators against the corresponding exterior radius operators. The
identity holds for every nonnegative parameter.
-/

open MeasureTheory Metric Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary.Ellipsoid
open Competitor ContinuousLinearMap

variable {n : ℕ} {T : E n →L[ℝ] E n} {u : U n} {x y : E n}


variable [NeZero n] {K Y : ConvexBody (E n)} {s t : ℝ}

noncomputable def coefficient (T : E n →L[ℝ] E n) (K Y : ConvexBody (E n))
    (f : U n → ℝ) (k : ℕ) : ℝ :=
  ∫ x, pair (test T k (normal K x)) (curvature Y k x) * f (normal K x) ∂surf K

theorem polynomial (hn : 2 ≤ n) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n)
    (h : Function.Injective T) (ht : 0 ≤ t) {f : U n → ℝ} (hf : Continuous f) :
    (∫ u, f u ∂areaMeasure (n-1) (K+t • body T)) =
      ∑ k ∈ Finset.range (n+1), t^k * coefficient T K Y f k := by
  obtain ⟨c,hc⟩ := point_lipschitz h
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hm := summand_surface_change hn hi hs he (zero_mem T)
    (fun u => supporting (nonzero h u)) (fun u _ => unique (nonzero h u)) hc
    (R := radius T) (fun u => point_deriv (nonzero h u))
    (fun u => radius_continuousAt (nonzero h u))
    (fun u => radius_tangent (nonzero h u)) ht f hf.measurable
    ⟨b,fun u => hb u (mem_univ _)⟩
  rw [hm]
  let F := fun k x => pair (test T k (normal K x)) (curvature Y k x) * f (normal K x)
  calc
    _ = ∫ x, ∑ k ∈ Finset.range (n+1), t^k * F k x ∂surf K := by
      have hd : ∀ᵐ x ∂surf K, DifferentiableAt ℝ (gauss Y) x := by
        subst K
        exact gauss_ae_surf hn hs ⟨0,hi⟩
      apply integral_congr_ae
      filter_upwards [hd,ae_frontier K] with x hd' hx
      have hx' := mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx)
      rw [he] at hx'
      have hpos : 0 < coreDist Y x := (coreDist_eq hs.le hx').symm ▸ hs
      rw [area_multiplier h _ ht hpos hd',Finset.sum_mul]
      simp only [F,mul_assoc]
    _ = _ := by
      rw [integral_finsetSum _ (fun k _ => (pair_integrable hn hs ⟨0,hi⟩ he h k hf).const_mul (t^k))]
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

end Dar.Boundary.Ellipsoid
