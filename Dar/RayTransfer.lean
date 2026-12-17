module

public import Dar.RaySurface

@[expose] public section

/-!
# Normal rays and boundary area

An ambient almost-everywhere assertion that propagates along open
normal rays holds at boundary almost every point of every positive
parallel body. The exceptional set may meet the core.
-/

open MeasureTheory Metric Set Convex ConvexBody Filter Topology
open scoped Pointwise NNReal ENNReal RealInnerProductSpace

namespace Dar.Boundary
open Competitor

variable {n : ℕ} {Y : ConvexBody (E n)} {s : ℝ}


theorem coneMap_ray {u : U n} {y : E n} (hy : (u,y) ∈ bundle Y)
    (a : E n) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    coneMap Y s a (y + t • u.val) = t • (y + s • u.val - a) := by
  obtain ⟨he,_⟩ := parallel_point ht.le (parallel_bundle ht.le hy)
  have he' : nearest Y (y + t • u.val) = y := (add_right_cancel he).symm
  rw [coneMap,he',add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le,
    mem_sphere_zero_iff_norm.mp u.property,mul_one,smul_sub,smul_sub,smul_add,smul_comm s t]
  abel

theorem ray_transfer [NeZero n] (hn : 2 ≤ n) (hs : 0 < s)
    (hi : (interior ((Y + s • unitBall n) : Set (E n))).Nonempty)
    {p : E n → Prop} (hm : MeasurableSet {x | p x})
    (hv : ∀ᵐ x ∂volume, x ∉ Y → p x)
    (hr : ∀ (u : U n) (y : E n), (u,y) ∈ bundle Y →
      ∀ t : ℝ, 0 < t → p (y + t • u.val) → p (y + s • u.val)) :
    ∀ᵐ x ∂surf (Y + s • unitBall n), p x := by
  obtain ⟨a,ha⟩ := hi
  refine surface_cone hn ha hm (coneMap_null Y s a (ae_iff.mp hv)) ?_
  intro x hx hbad t ht
  let u := normal (Y + s • unitBall n) x
  have hbu : (u,x) ∈ bundle (Y + s • unitBall n) :=
    mem_bundle_iff.mpr (normal_spec ⟨a,ha⟩ hx)
  obtain ⟨he,hb⟩ := parallel_point hs.le hbu
  refine ⟨nearest Y x + t • u.val,?_,(coneMap_ray hb a s ht).trans ?_⟩
  · intro hp
    apply hbad
    rw [he]
    apply hr u _ hb t ht
    apply hp
    intro hmem
    have hle := ConvexBody.inner_le_innerSupportFun u.val hmem
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp u.property,one_pow,mul_one] at hle
    have hu : ⟪nearest Y x,u.val⟫ = Y.innerSupportFun u.val := hb.2
    linarith
  · rw [← he]

end Dar.Boundary
