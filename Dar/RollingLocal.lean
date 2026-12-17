module

public import Dar.RollingRay
public import Dar.RollingSector

@[expose] public section

/-!
# Locality on a contact patch

Where the projection to L lies in the interior of K, it is also the
projection to their intersection. The two distance functions and their
unit gradients therefore agree on a neighborhood of the point.
-/

open Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {x : E n} {u : U n} {s t : ℝ}

theorem nearest_inter (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hp : nearest L x ∈ K) : nearest C x = nearest L x :=
  nearest_eq_of_support (hi.symm.subset ⟨hp,nearest_mem L x⟩)
    fun z hz => nearest_support L x z (hi.subset hz).2

theorem nearest_patch (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (ht : 0 ≤ t) (hx : (u,x) ∈ bundle (L+t • unitBall n)) (hp : (u,x) ∈ patch K t) :
    nearest C =ᶠ[𝓝 x] nearest L := by
  change x - t • u.val ∈ interior (K : Set (E n)) at hp
  rw [(parallel_point ht hx).1,add_sub_cancel_right] at hp
  filter_upwards [(nearest_lipschitz L).continuous.continuousAt
    (isOpen_interior.mem_nhds hp)] with y hy
  exact nearest_inter hi (interior_subset hy)

theorem parallel_patch (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (ht : 0 ≤ t) (hx : (u,x) ∈ bundle (L+t • unitBall n)) (hp : (u,x) ∈ patch K t) :
    ∀ᶠ y in 𝓝 x, y ∈ C+t • unitBall n ↔ y ∈ L+t • unitBall n := by
  filter_upwards [nearest_patch hi ht hx hp] with y hy
  rw [mem_parallel_iff ht,mem_parallel_iff ht,coreDist,coreDist,hy]

theorem gauss_patch (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (ht : 0 ≤ t) (hx : (u,x) ∈ bundle (L+t • unitBall n)) (hp : (u,x) ∈ patch K t) :
    gauss C =ᶠ[𝓝 x] gauss L := by
  filter_upwards [nearest_patch hi ht hx hp] with y hy
  rw [gauss,gauss,hy]

theorem shape_patch (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (ht : 0 ≤ t) (hx : (u,x) ∈ bundle (L+t • unitBall n)) (hp : (u,x) ∈ patch K t) :
    shape C x = shape L x :=
  (gauss_patch hi ht hx hp).fderiv_eq

theorem gauss_parallel (hs : 0 ≤ s) (hx : 0 < coreDist (Y+s • unitBall n) x) :
    gauss (Y+s • unitBall n) =ᶠ[𝓝 x] gauss Y := by
  filter_upwards [(coreDist_continuous _).continuousAt.eventually_const_lt hx] with z hz
  obtain ⟨he,hb⟩ := parallel_point hs (gauss_bundle hz)
  have he' : nearest Y (nearest (Y+s • unitBall n) z) +
      (s + coreDist (Y+s • unitBall n) z) • gauss (Y+s • unitBall n) z = z := by
    rw [add_smul,←add_assoc,←he]
    exact gauss_decomp _ _
  have heq := gauss_ray hb (add_pos_of_nonneg_of_pos hs hz)
  change gauss Y (_ + _ • gauss (Y+s • unitBall n) z) = gauss (Y+s • unitBall n) z at heq
  rw [he'] at heq
  exact heq.symm

theorem shape_parallel (hs : 0 ≤ s) (hx : 0 < coreDist (Y+s • unitBall n) x) :
    shape (Y+s • unitBall n) x = shape Y x :=
  (gauss_parallel hs hx).fderiv_eq

theorem gauss_patch_core (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hs : 0 ≤ s) (he : L = Y+s • unitBall n) (ht : 0 < t)
    (hx : (u,x) ∈ bundle (L+t • unitBall n)) (hp : (u,x) ∈ patch K t) :
    gauss C =ᶠ[𝓝 x] gauss Y := by
  subst L
  exact (gauss_patch hi ht.le hx hp).trans
    (gauss_parallel hs (by rw [coreDist_eq ht.le hx]; exact ht))

theorem shape_patch_core (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hs : 0 ≤ s) (he : L = Y+s • unitBall n) (ht : 0 < t)
    (hx : (u,x) ∈ bundle (L+t • unitBall n)) (hp : (u,x) ∈ patch K t) :
    shape C x = shape Y x :=
  (gauss_patch_core hi hs he ht hx hp).fderiv_eq

end Dar.Boundary
