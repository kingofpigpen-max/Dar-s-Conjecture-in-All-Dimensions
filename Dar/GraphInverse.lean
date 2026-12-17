module

public import Dar.GraphCoordinates
public import Dar.SectionContact

@[expose] public section

/-!
# Inverse forms in coordinates on the graph

The transverse range lies in the tangent hyperplane. Its projection to
the graph coordinates is consequently injective. The same identification
is used at all parameters. A fixed congruence thus preserves the midpoint
identity even if the original matrices are singular.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Dar.Transverse

open Prekopa ContinuousLinearMap

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {A : X →L[ℝ] X} {B : Y →L[ℝ] Y} {d : ℝ} {T : X ≃L[ℝ] Y}

def Related (T : X ≃L[ℝ] Y) (d : ℝ) (A : X →L[ℝ] X) (B : Y →L[ℝ] Y) :=
  ∀ x y, ⟪B (T x),T y⟫ = d * ⟪A x,y⟫

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem Related.definite (h : Related T d A B) (hd : 0 < d) (ha : Definite A) :
    Definite B := by
  intro y hy
  obtain ⟨x,rfl⟩ := T.surjective y
  rw [h]
  exact mul_pos hd (ha x (fun he => hy (by rw [he,map_zero])))

theorem Related.inverse (h : Related T d A B) (hd : 0 < d) (ha : Definite A) (x : X) :
    B.inverse (d • T.symm.toContinuousLinearMap.adjoint x) = T (A.inverse x) := by
  have he : B (T (A.inverse x)) = d • T.symm.toContinuousLinearMap.adjoint x := by
    apply ext_inner_right ℝ
    intro y
    obtain ⟨v,rfl⟩ := T.surjective y
    rw [h,real_inner_smul_left,adjoint_inner_left,← ringInverse_eq_inverse,ha.inverse_apply]
    simp
  rw [← he,← ringInverse_eq_inverse]
  change (Ring.inverse B * B) (T (A.inverse x)) = _
  rw [Ring.inverse_mul_cancel _ (h.definite hd ha).isUnit]
  rfl

theorem Related.midpoint {A₁ A₂ : X →L[ℝ] X} {B₁ B₂ : Y →L[ℝ] Y}
    (h : Related T d A B) (h₁ : Related T d A₁ B₁) (h₂ : Related T d A₂ B₂)
    (hd : 0 < d) (ha : Definite A) (ha₁ : Definite A₁) (ha₂ : Definite A₂)
    (hm : B.inverse = _root_.midpoint ℝ B₁.inverse B₂.inverse) :
    A.inverse = _root_.midpoint ℝ A₁.inverse A₂.inverse := by
  ext x
  apply T.injective
  rw [← h.inverse hd ha,hm,midpoint_eq_smul_add,midpoint_eq_smul_add,smul_apply,
    add_apply,smul_apply,add_apply,map_smul T,map_add T,h₁.inverse hd ha₁,h₂.inverse hd ha₂]

end Dar.Transverse

namespace Dar.Boundary.Chart

open Competitor Transverse
variable {j : ℕ} {e v : U j} {W : Submodule ℝ (E j)}

noncomputable def plane (e : U j) (W : Submodule ℝ (E j)) : Submodule ℝ (base e) :=
  LinearMap.range ((project e).comp W.subtypeL).toLinearMap

noncomputable def planeEquiv (hp : 0 < ⟪v.val,e.val⟫)
    (hw : ∀ x ∈ W, ⟪v.val,x⟫ = 0) : W ≃L[ℝ] plane e W :=
  (LinearEquiv.ofInjective ((project e).comp W.subtypeL).toLinearMap (by
    intro a b hab
    change project e a.val = project e b.val at hab
    apply Subtype.ext
    have he := congrArg (incline e v) hab
    rwa [incline_project e hp (hw _ a.property),incline_project e hp (hw _ b.property)] at he
    )).toContinuousLinearEquiv

theorem related_block {Z : Type*} (B : Z → E j →L[ℝ] E j) (z : Z)
    (hp : 0 < ⟪v.val,e.val⟫) (hw : ∀ x ∈ W, ⟪v.val,x⟫ = 0) :
    Transverse.Related (planeEquiv hp hw) ⟪v.val,e.val⟫⁻¹
      (Transverse.restrict W B z) (Sections.row (plane e W) (congruence e v (B z))) := by
  intro x y
  simp only [Sections.row,Transverse.restrict,ContinuousLinearMap.comp_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  change ⟪congruence e v (B z) (project e x.val),project e y.val⟫ =
    _ * ⟪B z x.val,y.val⟫
  rw [congruence_inner,incline_project e hp (hw _ x.property),incline_project e hp (hw _ y.property)]

end Dar.Boundary.Chart
