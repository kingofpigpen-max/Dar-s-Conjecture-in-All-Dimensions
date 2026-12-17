module

public import Dar.SmoothOrder
public import Dar.RollingLocal

@[expose] public section

/-!
# Translation and choice of the parallel core

Translating both a body and its core does not change the integral of
a curvature test on the sphere. Nor does changing the core by a
smaller parallel offset.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

variable {n k : ℕ} {K Y : ConvexBody (E n)} {s t : ℝ}

theorem nearest_vadd (Y : ConvexBody (E n)) (a x : E n) :
    nearest (a +ᵥ Y) (a+x) = a + nearest Y x := by
  apply nearest_eq_of_support
  · change _ ∈ (↑(a +ᵥ Y) : Set (E n))
    rw [coe_vadd]
    exact ⟨_,nearest_mem Y x,rfl⟩
  · intro z hz
    change z ∈ (↑(a +ᵥ Y) : Set (E n)) at hz
    rw [coe_vadd] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    change ⟪a+x-(a+nearest Y x),a+y-(a+nearest Y x)⟫ ≤ 0
    rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
    exact nearest_support Y x y hy

theorem shape_vadd (Y : ConvexBody (E n)) (a x : E n) :
    shape (a +ᵥ Y) (a+x) = shape Y x := by
  have he : (fun z => gauss (a +ᵥ Y) (a+z)) = gauss Y := by
    ext z : 1
    rw [gauss,gauss,nearest_vadd,add_sub_add_left_eq_sub]
  rw [shape,shape,←fderiv_comp_add_left,he]

theorem body_vadd_sum (a b : E n) (K L : ConvexBody (E n)) :
    (a +ᵥ K) + (b +ᵥ L) = (a+b) +ᵥ (K+L) := by
  apply ConvexBody.ext
  rw [coe_add,coe_vadd,coe_vadd,coe_vadd,coe_add]
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x+y,⟨_,hx,_,hy,rfl⟩,show a+b+(x+y)=a+x+(b+y) by abel⟩
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨_,hx,rfl⟩,_,⟨_,hy,rfl⟩,show a+x+(b+y)=a+b+(x+y) by abel⟩

theorem body_vadd_left (a : E n) (K L : ConvexBody (E n)) :
    (a +ᵥ K)+L = a +ᵥ (K+L) := by
  simpa only [zero_vadd,add_zero] using body_vadd_sum a 0 K L

variable [NeZero n]

theorem curvatureValue_shift (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (a : E n) (Y : ConvexBody (E n)) {f : U n → ℝ} (hf : Continuous f) (v : Blade n k) :
    curvatureValue (a +ᵥ K) (a +ᵥ Y) f v = curvatureValue K Y f v := by
  have hi' : (interior (↑(a +ᵥ K) : Set (E n))).Nonempty := by
    rw [coe_vadd,interior_vadd]; exact hi.image _
  have hm : AEMeasurable (fun x => ⟪curvature (a +ᵥ Y) k x v,v⟫ * f (normal (a +ᵥ K) x))
      (surf (a +ᵥ K)) := ((measurable_curvature_test (a +ᵥ Y) v).aemeasurable
    (μ := surf (a +ᵥ K))).mul (hf.measurable.comp_aemeasurable (ae_normal hn hi'))
  rw [←(surf_shift K a).map_eq] at hm
  rw [curvatureValue,curvatureValue,←(surf_shift K a).map_eq,
    integral_map (surf_shift K a).measurable.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_shift hn hi a] with x hx
  simp only [Function.comp_apply] at hx
  simp only [curvature,shape_vadd,hx]

theorem curvatureValue_core (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 ≤ s) (ht : 0 < t) (he : K = (Y+s • unitBall n)+t • unitBall n)
    (f : U n → ℝ) (v : Blade n k) :
    curvatureValue K (Y+s • unitBall n) f v = curvatureValue K Y f v := by
  subst K
  apply integral_congr_ae
  filter_upwards [ae_frontier _] with x hx
  have h₀ : 0 < coreDist (Y+s • unitBall n) x := by
    rw [coreDist_eq ht.le (mem_bundle_iff.mpr (normal_spec hi hx))]
    exact ht
  simp only [curvature,shape_parallel hs h₀]

end Dar.Boundary
