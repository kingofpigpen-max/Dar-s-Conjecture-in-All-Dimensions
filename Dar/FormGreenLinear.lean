module

public import Dar.FormGreenEnergy

@[expose] public section

/-!
# Linearity of the two equations and of the boundary condition
-/

open Module Metric Filter TauCeti Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {F B H Z : W → ℝ} {t p : ℝ} {u : sphere (0 : W) 1}

def fields (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (n k : ℕ) [Fact (finrank ℝ W = n+1+1)] :
    Submodule ℝ (RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k) where
  carrier := {α | IsSmoothForm (𝓡 (n+1)) 2 α}
  add_mem' := fun ha hb => IsSmoothForm.add ha hb
  zero_mem' := IsSmoothForm.zero _
  smul_mem' := fun r _ ha => IsSmoothForm.smul ha r

def valueMap (u : sphere (0 : W) 1) : fields W n k →ₗ[ℝ] Form (Plane n) k where
  toFun α := center o α.val u
  map_add' α β := by
    rw [Submodule.coe_add,center,parameterPull,mpullback_add]
    rfl
  map_smul' r α := by
    rw [Submodule.coe_smul_of_tower,center,parameterPull,mpullback_smul]
    rfl

def dMap (u : sphere (0 : W) 1) : fields W n k →ₗ[ℝ] Form (Plane n) (k+1) where
  toFun α := centerD o α.val u
  map_add' α β := by
    rw [Submodule.coe_add,centerD,parameterPull,mpullback_add]
    exact extDeriv_add ((center_regular o α.prop u).differentiable (by norm_num) 0)
      ((center_regular o β.prop u).differentiable (by norm_num) 0)
  map_smul' r α := by
    rw [Submodule.coe_smul_of_tower,centerD,parameterPull,mpullback_smul]
    exact extDeriv_smul _ _

theorem covariant_center_add (α β : fields W n (k+1)) (Γ : Plane n → Plane n → Plane n →L[ℝ] Plane n)
    (x v : Plane n) :
    covariant Γ (parameterPull (ψ o u) (α+β).val) v x =
      covariant Γ (parameterPull (ψ o u) α.val) v x +
      covariant Γ (parameterPull (ψ o u) β.val) v x := by
  have he : parameterPull (ψ o u) (α+β).val =
      parameterPull (ψ o u) α.val + parameterPull (ψ o u) β.val := by
    rw [Submodule.coe_add,parameterPull,mpullback_add]
    rfl
  rw [he,covariant,fderiv_add ((center_regular o α.prop u).differentiable (by norm_num) x)
    ((center_regular o β.prop u).differentiable (by norm_num) x)]
  simp only [Pi.add_apply,_root_.add_apply,map_add,covariant]
  abel

theorem covariant_center_smul (r : ℝ) (α : fields W n (k+1))
    (Γ : Plane n → Plane n → Plane n →L[ℝ] Plane n) (x v : Plane n) :
    covariant Γ (parameterPull (ψ o u) (r • α).val) v x =
      r • covariant Γ (parameterPull (ψ o u) α.val) v x := by
  have he : parameterPull (ψ o u) (r • α).val = r • parameterPull (ψ o u) α.val := by
    rw [Submodule.coe_smul_of_tower,parameterPull,mpullback_smul]
    rfl
  rw [he,covariant,fderiv_const_smul ((center_regular o α.prop u).differentiable
    (by norm_num) x)]
  simp only [Pi.smul_apply,_root_.smul_apply,map_smul,covariant,smul_sub]

def traceMap (F B : W → ℝ) (u : sphere (0 : W) 1) :
    fields W n (k+1) →ₗ[ℝ] Form (Plane n) k where
  toFun α := centerTrace o F B α.val u
  map_add' α β := by
    simp only [centerTrace,metricTrace,covariantLinear,LinearMap.coe_mk,AddHom.coe_mk,
      covariant_center_add,ContinuousAlternatingMap.curryLeft_add,_root_.add_apply,
      Finset.sum_add_distrib]
  map_smul' r α := by
    simp only [centerTrace,metricTrace,covariantLinear,LinearMap.coe_mk,AddHom.coe_mk,
      covariant_center_smul,ContinuousAlternatingMap.curryLeft_smul,_root_.smul_apply,
      Finset.smul_sum,RingHom.id_apply]

def absoluteFields (H Z : W → ℝ) (p t : ℝ) (k : ℕ) :
    Submodule ℝ (fields W n (k+1)) where
  carrier := {α | Absolute o H Z p t α.val}
  zero_mem' := by
    intro u x _
    have hz : parameterPull (ψ o u) (0 : fields W n (k+1)).val = 0 := by
      rw [Submodule.coe_zero,parameterPull,mpullback_zero]
      rfl
    rw [hz]
    rfl
  add_mem' := by
    intro α β hα hβ u x hx
    have he : parameterPull (ψ o u) (α+β).val =
        parameterPull (ψ o u) α.val + parameterPull (ψ o u) β.val := by
      rw [Submodule.coe_add,parameterPull,mpullback_add]
      rfl
    rw [he,Pi.add_apply,ContinuousAlternatingMap.curryLeft_add,_root_.add_apply,
      hα u x hx,hβ u x hx,add_zero]
  smul_mem' := by
    intro r α hα u x hx
    have he : parameterPull (ψ o u) (r • α).val = r • parameterPull (ψ o u) α.val := by
      rw [Submodule.coe_smul_of_tower,parameterPull,mpullback_smul]
      rfl
    rw [he,Pi.smul_apply,ContinuousAlternatingMap.curryLeft_smul,_root_.smul_apply,hα u x hx,smul_zero]

end

end Dar.Forms.Projective.Pole
