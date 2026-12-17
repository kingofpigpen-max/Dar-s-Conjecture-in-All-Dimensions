module

public import Dar.NormalAverage
public import Dar.GibbsNoise
public import Dar.GibbsHomotopy

@[expose] public section

/-!
# The averaged field on the sphere

First pull back an ambient form by a radially parametrized Gibbs map.
Its restriction to the sphere is represented by an ambient exterior
vector. The averaging measure includes the radial parameter.
-/

open TauCeti Module Set Metric MeasureTheory NormedSpace exteriorPower
open scoped Manifold ContDiff RealInnerProductSpace

namespace Dar.Gibbs
open Competitor Boundary Vanishing

noncomputable section

variable {n k : ℕ} {F : E n → ℝ} {h : ℝ} {A : TopologicalSpace.Opens (U n)}

def radiusMap (F : E n → ℝ) (h : ℝ) (p : ℝ × E n) (x : E n) :=
  T F h p.2 (p.1 • x)

def candidate (F : E n → ℝ) (h : ℝ) (α : E n → E n [⋀^Fin k]→L[ℝ] ℝ)
    (p : ℝ × E n) (u : U n) : Blade n k :=
  (alternatingFormEquiv (E n) k).symm ((α (radiusMap F h p u.val)).compContinuousLinearMap
    (fderiv ℝ (radiusMap F h p ∘ NormedSpace.normalize) u.val))

def average (F : E n → ℝ) (h : ℝ) (α : E n → E n [⋀^Fin k]→L[ℝ] ℝ)
    (u : U n) : Blade n k :=
  ∫ p, candidate F h α p u ∂noiseMeasure n

theorem candidate_apply (F : E n → ℝ) (h : ℝ) (α : E n → E n [⋀^Fin k]→L[ℝ] ℝ)
    (p : ℝ × E n) (u : U n) (w : Fin k → E n) :
    ⟪candidate F h α p u,ιMulti ℝ k w⟫ =
      α (radiusMap F h p u.val)
        (fderiv ℝ (radiusMap F h p ∘ NormedSpace.normalize) u.val ∘ w) := by
  rw [candidate,inner_alternatingFormEquiv_symm_ιMulti]
  rfl

theorem normalize_at_unit (u : U n) : NormedSpace.normalize u.val = u.val :=
  normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere u)

theorem smooth_normalize (u : U n) : ContDiffAt ℝ ∞ NormedSpace.normalize u.val :=
  ((contDiffAt_id.norm ℝ (ne_zero_of_mem_unit_sphere u)).inv
    (norm_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere u))).smul contDiffAt_id

namespace Potential

variable [NeZero n] (H : Potential F) (hh : 0 < h)
include H hh

theorem radiusMap_smooth (p : ℝ × E n) : ContDiff ℝ ∞ (radiusMap F h p) :=
  (H.smooth_T hh p.2).comp (f := fun x : E n => p.1 • x) (by fun_prop)

theorem radiusMap_joint :
    ContDiff ℝ ∞ (fun q : (ℝ × E n) × E n => radiusMap F h q.1 q.2) := by
  have hb := H.smooth_center hh
  have ha := H.smooth_axis hh
  unfold radiusMap T
  fun_prop

theorem radiusMap_deriv (p : ℝ × E n) (u : U n) (v : E n) :
    fderiv ℝ (radiusMap F h p ∘ NormedSpace.normalize) u.val v =
      p.1 • fderiv ℝ (T F h p.2) (p.1 • u.val) (fderiv ℝ NormedSpace.normalize u.val v) := by
  let M := p.1 • (ContinuousLinearMap.id ℝ (E n))
  have hd : DifferentiableAt ℝ (T F h p.2) (M u.val) :=
    (H.smooth_T hh _).differentiable (by simp) _
  rw [fderiv_comp _ ((H.radiusMap_smooth hh _).differentiable (by simp) _)
    ((smooth_normalize _).differentiableAt (by simp)),normalize_at_unit]
  have he : fderiv ℝ (radiusMap F h p) u.val = (fderiv ℝ (T F h p.2) (M u.val)).comp M :=
    (hd.hasFDerivAt.comp u.val M.hasFDerivAt).fderiv
  rw [he,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  exact map_smul (fderiv ℝ (T F h p.2) (p.1 • u.val)) p.1 (fderiv ℝ NormedSpace.normalize u.val v)

theorem candidate_ray [Fact (finrank ℝ (E n) = n-1+1)] (a : A)
    (η : closedForms (𝓡 (n-1)) A k) (p : ℝ × E n) (u : U n)
    {Γ : E n → E n} (hd : DifferentiableAt ℝ Γ (radiusMap F h p u.val)) :
    candidate F h (weakPull Γ (pull a η)) p u =
      rayVector a η (Γ ∘ radiusMap F h p) u := by
  have h₁ : DifferentiableAt ℝ (radiusMap F h p ∘ NormedSpace.normalize) u.val :=
    ((H.radiusMap_smooth hh p).differentiable (by simp) _).comp _
    (smooth_normalize u |>.differentiableAt (by simp))
  have h₂ : DifferentiableAt ℝ Γ ((radiusMap F h p ∘ NormedSpace.normalize) u.val) := by
    rwa [Function.comp_apply,normalize_at_unit]
  rw [candidate,rayVector,weakPull,Function.comp_assoc,fderiv_comp _ h₂ h₁,
    Function.comp_apply,Function.comp_apply,normalize_at_unit]
  rfl

theorem radiusMap_continuous :
    Continuous (fun p : (ℝ × E n) × U n => radiusMap F h p.1 p.2.val) :=
  (H.radiusMap_joint hh).continuous.comp
    (f := fun p : (ℝ × E n) × U n => (p.1,p.2.val)) (by fun_prop)

set_option maxHeartbeats 600000 in
theorem radiusMap_fderiv :
    Continuous (fun p : (ℝ × E n) × U n =>
      fderiv ℝ (radiusMap F h p.1 ∘ NormedSpace.normalize) p.2.val) := by
  let f := fun p : (ℝ × E n) × E n => radiusMap F h p.1 p.2
  let I := ContinuousLinearMap.inr ℝ (ℝ × E n) (E n)
  have he (p : ℝ × E n) (u : U n) :
      fderiv ℝ (radiusMap F h p ∘ NormedSpace.normalize) u.val =
        ((fderiv ℝ f (p,u.val)).comp I).comp (fderiv ℝ NormedSpace.normalize u.val) := by
    rw [fderiv_comp _ ((H.radiusMap_smooth hh _).differentiable (by simp) _)
      ((smooth_normalize _).differentiableAt (by simp)),normalize_at_unit]
    have hv : HasFDerivAt (fun y : E n => (p,y)) I u.val :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have hw : HasFDerivAt f (fderiv ℝ f (p,u.val)) (p,u.val) :=
      ((H.radiusMap_joint hh).differentiable (by simp) _).hasFDerivAt
    exact congrArg (fun D : E n →L[ℝ] E n => D.comp (fderiv ℝ NormedSpace.normalize u.val))
      (hw.comp u.val hv).fderiv
  simp_rw [he]
  have hd : Continuous (fderiv ℝ f) := (H.radiusMap_joint hh).continuous_fderiv (by simp)
  have hn : Continuous (fun u : U n => fderiv ℝ NormedSpace.normalize u.val) :=
    continuous_iff_continuousAt.mpr fun u =>
      ((smooth_normalize u).continuousAt_fderiv (by simp)).comp continuous_subtype_val.continuousAt
  exact ((hd.comp (f:=fun p : (ℝ × E n) × U n => (p.1,p.2.val)) (by fun_prop)).clm_comp
    (continuous_const (y:=I))).clm_comp
      (hn.comp continuous_snd)

end Potential
end
end Dar.Gibbs
