module

public import Dar.FormApproxMinimum
public import Mathlib.Analysis.InnerProductSpace.Completion

@[expose] public section

/-!
# The pre-Hilbert space of smooth competitors

Polarization of the spherical action gives a positive semidefinite
form on all twice differentiable sections. It may have a kernel,
since the integral only sees the open superlevel. The completion
takes care of this kernel without imposing an extension condition
outside the level.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {H Z : W → ℝ} {p t : ℝ}

def sections (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (n k : ℕ) [Fact (finrank ℝ W = n+1+1)] :
    Submodule ℝ (RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)) where
  carrier := {α | IsSmoothForm (𝓡 (n+1)) 2 α}
  add_mem' := fun ha hb => IsSmoothForm.add ha hb
  zero_mem' := IsSmoothForm.zero _
  smul_mem' := fun r _ ha => IsSmoothForm.smul ha r

def readLinear (u : sphere (0 : W) 1) :
    sections W n k →ₗ[ℝ] Form (Plane n) (k+1) where
  toFun α := parameterPull (ψ o u) α.val 0
  map_add' α β := by
    rw [Submodule.coe_add,parameterPull,mpullback_add]
    rfl
  map_smul' c α := by
    rw [Submodule.coe_smul_of_tower,parameterPull,mpullback_smul]
    rfl

def kernel (H Z : W → ℝ) (p : ℝ) (k : ℕ) (u : sphere (0 : W) 1) :
    sections W n k →ₗ[ℝ] sections W n k →ₗ[ℝ] ℝ :=
  let L := hessian ((H + p • (Z-H)) ∘ lift o u) 0
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  let T := readLinear (k := k) o u
  let P : Form (Plane n) (k+1) →L[ℝ] Form (Plane n) (k+1) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM L.inverse
  (onSphere (Z-H) u ^ (k+2) * (components b L).det) •
    ((alternatingFormInner (Plane n) (k+1)).compl₁₂ (P.toLinearMap.comp T) T)

theorem kernel_self (α : sections W n k) (u : sphere (0 : W) 1) :
    kernel o H Z p k u α α = energy o H Z α.val u p := by
  rw [energy,weightedPair,← mul_assoc]
  rfl

def pairing (H Z : W → ℝ) (p : ℝ) (α β : sections W n k) (u : sphere (0 : W) 1) : ℝ :=
  (kernel o H Z p k u α β + kernel o H Z p k u β α) / 2

theorem pairing_self (α : sections W n k) (u : sphere (0 : W) 1) :
    pairing o H Z p α α u = energy o H Z α.val u p := by
  rw [pairing,kernel_self,add_self_div_two]

theorem pairing_eq (α β : sections W n k) :
    pairing o H Z p α β = fun u =>
      (energy o H Z (α+β).val u p - energy o H Z α.val u p - energy o H Z β.val u p) / 2 := by
  funext u
  rw [pairing,← kernel_self,← kernel_self,← kernel_self]
  simp only [map_add,LinearMap.add_apply]
  ring

variable [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]

theorem pairing_integrable (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) (α β : sections W n k) :
    IntegrableOn (pairing o H Z p α β) {u | t < onSphere (Z-H) u} (roundMeasure W n) := by
  have hi (γ : sections W n k) := energy_integrable o hH hZ hp ht (α := γ.val) γ.prop
  rw [pairing_eq]
  exact (((hi (α+β)).sub (hi α)).sub (hi β)).div_const _

@[instance_reducible] def energyCore (k : ℕ) (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) : PreInnerProductSpace.Core ℝ (sections W n k) where
  inner α β := ∫ u in {u | t < onSphere (Z-H) u}, pairing o H Z p α β u ∂(roundMeasure W n)
  conj_inner_symm α β := by
    rw [RCLike.conj_to_real]
    congr 1
    funext u
    rw [pairing,pairing,add_comm]
  re_inner_nonneg α := by
    simp only [pairing_self]
    exact action_nonneg o (α := α.val) hH hZ hp ht
  add_left α β γ := by
    rw [← integral_add (pairing_integrable o hH hZ hp ht α γ)
      (pairing_integrable o hH hZ hp ht β γ)]
    congr 1
    funext u
    simp only [pairing,map_add,LinearMap.add_apply]
    ring
  smul_left α β c := by
    rw [RCLike.conj_to_real,← integral_const_mul]
    congr 1
    funext u
    simp only [pairing,map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring

end

end Dar.Forms.Projective.Pole
