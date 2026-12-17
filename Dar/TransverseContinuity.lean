module

public import Mathlib.Analysis.Convex.Continuous
public import Dar.Transverse

@[expose] public section

/-!
# Continuity of the inverse transverse form

Each quadratic evaluation is convex in the parameter. Polarizing
these evaluations gives continuity in the operator norm. On the
common range the restricted form is invertible throughout the domain.
-/

open Set
open scoped RealInnerProductSpace

namespace Dar.Transverse.Joint
open Prekopa

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ F] {O : Set X} {A : X → Operator F} {x : X}

omit [FiniteDimensional ℝ F] in
theorem continuous_quad (h : Joint O A) (v : F) :
    ContinuousOn (fun z => ⟪A z v,v⟫) O := by
  refine ConvexOn.continuousOn h.isOpen ⟨h.convex,?_⟩
  intro x hx y hy a b ha hb he
  have hh := h.bound _ hx _ hy v v b ⟨hb,by linarith⟩
  rw [show 1-b=a by linarith,← add_smul,he,one_smul] at hh
  exact hh

omit [FiniteDimensional ℝ F] in
theorem continuous_entry (h : Joint O A) (v w : F) :
    ContinuousOn (fun z => ⟪w,A z v⟫) O := by
  have hc := (((h.continuous_quad (v+w)).sub (h.continuous_quad v)).sub
    (h.continuous_quad w)).div_const 2
  refine hc.congr ?_
  intro z hz
  have he : ⟪A z w,v⟫ = ⟪w,A z v⟫ := (h.positive _ hz).isSymmetric _ _
  simp only [Pi.sub_apply,map_add,inner_add_left,inner_add_right,he]
  rw [real_inner_comm w (A z v)]
  ring

theorem continuous (h : Joint O A) : ContinuousOn A O := by
  apply continuousOn_clm_apply.mpr
  intro v
  let e := stdOrthonormalBasis ℝ F
  have hc := continuousOn_finsetSum Finset.univ
    (fun i _ => (h.continuous_entry v (e i)).smul (continuousOn_const (c := e i)))
  refine hc.congr fun z _ => ?_
  simpa only [OrthonormalBasis.repr_apply_apply] using! (e.sum_repr (A z v)).symm

theorem restrict_continuous (h : Joint O A) (W : Submodule ℝ F) :
    ContinuousOn (restrict W A) O := by
  apply continuousOn_clm_apply.mpr
  intro v
  exact W.orthogonalProjectionOnto.continuous.comp_continuousOn
    (continuousOn_clm_apply.mp h.continuous v.val)

theorem radius_continuous (h : Joint O A) (hx : x ∈ O) :
    ContinuousOn (radius (LinearMap.range (A x).toLinearMap) A) O := by
  unfold radius
  rw [← ContinuousLinearMap.ringInverse_eq_inverse]
  intro z hz
  exact (differentiableAt_inverse (𝕜 := ℝ) (h.restrict_definite hx hz).isUnit).continuousAt
    |>.comp_continuousWithinAt (h.restrict_continuous _ z hz)

end Dar.Transverse.Joint
