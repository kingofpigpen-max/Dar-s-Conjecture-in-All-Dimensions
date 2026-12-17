module

public import Dar.SmoothGeometry
public import Dar.FormNormalAction
public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume

@[expose] public section

/-!
# Area density in horizontal coordinates

At each normal the horizontal frame conjugates the support Hessian
to its tangential restriction. The determinant, and hence the density
of area measure, is independent of the choice of frame.
-/

open Set Metric ConvexBody Filter Topology Module MeasureTheory TauCeti
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary.Smoothing
open Competitor Forms.Projective Forms.Projective.Pole SmoothSummand

variable {n : ℕ} [Fact (finrank ℝ (E (n+1+1)) = n+1+1)]
    (o : Orientation ℝ (E (n+1+1)) (Fin (n+1+1)))
    {K : ConvexBody (E (n+1+1))}

theorem det_eq (hk : K.IsC2Plus) (u : U (n+1+1)) :
    (hessian (K.innerSupportFun ∘ lift o u) 0).det =
      LinearMap.det (tangentialHessian K.innerSupportFun u.val) := by
  let W := (ℝ ∙ u.val)ᗮ
  let J := (horizontal o u).toLinearMap.codRestrict W fun x =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horizontal_orthogonal o u x)
  have hb : Function.Bijective J := by
    constructor
    · intro x y he
      have hxy : horizontal o u x = horizontal o u y := congrArg Subtype.val he
      apply ext_inner_right ℝ
      intro z
      rw [← horizontal_inner o u x z,← horizontal_inner o u y z,hxy]
    · intro v
      obtain ⟨x,hx⟩ := horizontal_surj o u
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property)
      exact ⟨x,Subtype.ext hx⟩
  let e := LinearEquiv.ofBijective J hb
  let R := hessian (K.innerSupportFun ∘ lift o u) 0
  have he : e.toLinearMap.comp (R.toLinearMap.comp e.symm.toLinearMap) =
      tangentialHessian K.innerSupportFun u.val := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := e.surjective v
    change e (R (e.symm (e x))) = _
    rw [e.symm_apply_apply,tangentialHessian_apply]
    change e (R x) = W.orthogonalProjectionOnto (SmoothSummand.radius K u.val (horizontal o u x))
    have hh : horizontal o u (R x) = SmoothSummand.radius K u.val (horizontal o u x) :=
      DFunLike.congr_fun (horizontal_hessian o hk u) x
    rw [← hh]
    exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e (R x))).symm
  exact (LinearMap.det_conj R.toLinearMap e).symm.trans (congrArg LinearMap.det he)

theorem density_continuous (hk : K.IsC2Plus) :
    Continuous (fun u : U (n+1+1) => (hessian (K.innerSupportFun ∘ lift o u) 0).det) := by
  have hc := continuous_mixedDiscriminant_tangentialHessian (by omega : 1 ≤ n+1+1)
    (F := fun _ => K.innerSupportFun) (fun _ => (isC2Plus_iff.mp hk).1)
    (fun _ x _ h => K.innerSupportFun_smul_of_nonneg x h)
  simp only [LinearMap.mixedDiscriminant_const] at hc
  exact hc.congr fun u => (det_eq o hk u).symm

theorem density_nonneg (hk : K.IsC2Plus) (u : U (n+1+1)) :
    0 ≤ (hessian (K.innerSupportFun ∘ lift o u) 0).det := by
  rw [det_eq o hk u,← LinearMap.mixedDiscriminant_const]
  apply LinearMap.mixedDiscriminant_nonneg_of_isPositive
  intro j
  refine ⟨tangentialHessian_isSymmetric (isC2Plus_iff.mp hk).1
    (ne_zero_of_mem_unit_sphere u),fun v => ?_⟩
  by_cases hv : v = 0
  · subst v; simp
  exact (hk.tangentialHessian_pos u hv).le

theorem area_density (hk : K.IsC2Plus) :
    areaMeasure ((n+1+1)-1) K = (roundMeasure (E (n+1+1)) n).withDensity
      (fun u => ENNReal.ofReal (hessian (K.innerSupportFun ∘ lift o u) 0).det) := by
  have he : areaMeasure ((n+1+1)-1) K = mixedAreaMeasure (fun _ : Fin ((n+1+1)-1) => K) := by
    rw [areaMeasure_def]
    congr 1
    exact funext fun i => ite_eq_left i.isLt
  rw [he,mixedAreaMeasure_eq_withDensity_of_isC2Plus (by omega) (fun _ => hk),
    roundMeasure,riemannianVolume_sphere_eq_toSphere]
  simp only [LinearMap.mixedDiscriminant_const,det_eq o hk]

end Dar.Boundary.Smoothing
