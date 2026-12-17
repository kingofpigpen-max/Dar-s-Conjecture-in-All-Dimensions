module

public import Dar.TransverseChart

@[expose] public section

/-!
# The section forms in complementary degree

The map from ambient forms to complementary forms is independent
of the parameter on the chart. It is onto, even if the section
Hessian has a nontrivial kernel.
-/

open Module Set MeasureTheory
open scoped RealInnerProductSpace

namespace Dar.Transverse.Sheet
open Prekopa

variable {G X Y F : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : Sheet G X Y F)
  [FiniteDimensional ℝ F] {k l : ℕ}

noncomputable def project : F →ₗ[ℝ] S.space := S.space.orthogonalProjectionOnto.toLinearMap

theorem project_surjective : Function.Surjective S.project :=
  fun a => ⟨a.val,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _⟩

theorem project_inner {z : X × Y} (hz : z ∈ S.O) (a b : F) :
    ⟪S.A z a,b⟫ = ⟪restrict S.space S.A z (S.project a),S.project b⟫ := by
  have hm : S.A z a ∈ S.space := by
    rw [space,S.joint.range_eq S.base hz]
    exact ⟨a,rfl⟩
  let u : S.space := ⟨S.A z a,hm⟩
  change ⟪S.A z a,b⟫ = ⟪restrict S.space S.A z (S.space.orthogonalProjectionOnto a),
    S.space.orthogonalProjectionOnto b⟫
  rw [S.joint.restrict_apply S.base hz]
  change ⟪u.val,b⟫ = ⟪S.space.orthogonalProjectionOnto u.val,S.space.orthogonalProjectionOnto b⟫
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

theorem project_wedge {z : X × Y} (hz : z ∈ S.O) (v : ⋀[ℝ]^k F) :
    ⟪exteriorPower.map k (S.A z).toLinearMap v,v⟫ =
      ⟪wedge k (restrict S.space S.A z) (exteriorPower.map k S.project v),
        exteriorPower.map k S.project v⟫ := by
  have he := wedge_gram (A := S.A z) ((restrict S.space S.A z).toLinearMap ∘ₗ S.project)
    S.project (S.project_inner hz) v v
  rw [exteriorPower.map_comp,LinearMap.comp_apply] at he
  exact he

noncomputable def bridge (hk : k+l = finrank ℝ S.space) :
    ↥(⋀[ℝ]^k G) →ₗ[ℝ] ↥(⋀[ℝ]^l S.space) :=
  (Hodge.dual hk).toLinearMap ∘ₗ exteriorPower.map k S.project ∘ₗ exteriorPower.map k S.T

theorem bridge_surjective (hk : k+l = finrank ℝ S.space) :
    Function.Surjective (S.bridge hk) :=
  (Hodge.dual hk).surjective.comp ((exteriorPower.map_surjective S.project_surjective).comp
    (exteriorPower.map_surjective S.surj))

variable [FiniteDimensional ℝ G] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

omit [FiniteDimensional ℝ G] in
theorem form_zero (hk : finrank ℝ S.space < k) (a : X) (v : ⋀[ℝ]^k G) : S.form a v = 0 := by
  have h : Subsingleton (↥(⋀[ℝ]^k S.space)) :=
    Module.finrank_zero_iff.mp (by rw [exteriorPower.finrank_eq,Nat.choose_eq_zero_of_lt hk])
  have hm : MeasurableSet (fiber S.O a) :=
    (S.joint.isOpen.preimage (continuous_const.prodMk continuous_id)).measurableSet
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem hm] with t ht
  rw [S.project_wedge (z := (a,t)) ht,Subsingleton.elim (exteriorPower.map k S.project _) 0,
    inner_zero_right,mul_zero,Pi.zero_apply]

noncomputable def scalar (R : X × Y →ᴬ[ℝ] Operator S.space) (z : X × Y) :=
  S.f z / LinearMap.det (R z).toLinearMap

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ G] [FiniteDimensional ℝ F] [FiniteDimensional ℝ Y] [BorelSpace Y] in
private theorem integral_quad {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {s : Set Y} {g : Y → Operator V} {μ : Measure Y}
    (hi : IntegrableOn g s μ) (v : V) : ⟪(∫ t in s, g t ∂μ) v,v⟫ = ∫ t in s, ⟪g t v,v⟫ ∂μ := by
  have hi' : IntegrableOn (fun t => g t v) s μ := (ContinuousLinearMap.apply ℝ V v).integrable_comp hi
  rw [ContinuousLinearMap.integral_apply hi]
  simp_rw [real_inner_comm v]
  exact (integral_inner hi' v).symm

omit [FiniteDimensional ℝ G] [FiniteDimensional ℝ F] [FiniteDimensional ℝ Y] [BorelSpace Y] in
private theorem smul_quad {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : ℝ) (A : Operator V) (v : V) : ⟪(c • A) v,v⟫ = c * ⟪A v,v⟫ := by
  rw [smul_apply,real_inner_smul_left]

variable {S} {R : X × Y →ᴬ[ℝ] Operator S.space}
  (hr : EqOn R (radius S.space S.A) S.O)
include hr

omit [FiniteDimensional ℝ G] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem pos_R (z) (hz : z ∈ S.O) : (R z).IsPositive := by
  rw [hr hz]
  exact S.joint.radius_positive S.base hz

omit [FiniteDimensional ℝ G] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem definite_R (z) (hz : z ∈ S.O) : Definite (R z) := by
  rw [hr hz]
  exact S.joint.radius_definite S.base hz

omit [FiniteDimensional ℝ G] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem scalar_smooth : ContDiffOn ℝ 2 (S.scalar R) S.O :=
  quotient_smooth (pos_R hr) (definite_R hr) S.smooth

omit [FiniteDimensional ℝ G] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem scalar_positive (z) (hz : z ∈ S.O) : 0 < S.scalar R z :=
  div_pos (S.pos z hz) (det_pos (pos_R hr _ hz) (definite_R hr _ hz))

omit [FiniteDimensional ℝ G] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem scalar_log : ConcaveOn ℝ S.O (Real.log ∘ S.scalar R) := by
  refine (S.joint.leading_log S.base S.pos S.concave).congr ?_
  intro z hz
  simp only [Function.comp_apply,scalar,hr hz,space]

omit [FiniteDimensional ℝ G] in
theorem form_eq (hk : k+l = finrank ℝ S.space) (a : X) (v : ⋀[ℝ]^k G) :
    S.form a v = ⟪marginal S.O (weighted l (S.scalar R) R) a (S.bridge hk v),S.bridge hk v⟫ := by
  have hi := weighted_integrable l R S.joint.isOpen S.compact (scalar_smooth hr)
    (scalar_positive hr) (scalar_log hr) a
  have hm : MeasurableSet (fiber S.O a) :=
    (S.joint.isOpen.preimage (continuous_const.prodMk continuous_id)).measurableSet
  rw [marginal,integral_quad hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hm] with t ht
  have hei : R (a,t) * restrict S.space S.A (a,t) = 1 := by
    rw [hr ht]
    exact S.joint.radius_restrict S.base ht
  have hp := det_pos (pos_R hr (a,t) ht) (definite_R hr (a,t) ht)
  rw [S.project_wedge (z := (a,t)) ht,weighted,smul_quad]
  unfold bridge
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.comp_apply,Hodge.transform hk hei,
    scalar,← mul_assoc,div_mul_cancel₀ _ hp.ne']

end Dar.Transverse.Sheet
