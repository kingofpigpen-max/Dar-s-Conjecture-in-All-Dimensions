module

public import Dar.CurvatureLower
public import Dar.ScaleContacts

@[expose] public section

open Set MeasureTheory ConvexBody Filter Topology
open scoped Pointwise RealInnerProductSpace ENNReal NNReal

namespace Dar.Boundary
open Competitor

variable {n k r : ℕ} {c d : ℝ} {K Y : ConvexBody (E n)}

/-!
# Homogeneity of the joint boundary measure

A positive dilation fixes the normal and dilates the boundary point.
The induced measure has degree one less than the ambient dimension.
-/

theorem dilate_interior (hc : 0 < c) (hi : (interior (K : Set (E n))).Nonempty) :
    (interior (↑(c • K) : Set (E n))).Nonempty := by
  rw [coe_smul,interior_smul₀ hc.ne']
  exact hi.image _

theorem dilate_frontier (hc : 0 < c) (K : ConvexBody (E n)) :
    (fun x => c • x) ⁻¹' frontier (↑(c • K) : Set (E n)) = frontier (K : Set (E n)) := by
  let e := (LinearEquiv.smulOfNeZero ℝ (E n) c hc.ne').toContinuousLinearEquiv.toHomeomorph
  have h : (↑(c • K) : Set (E n)) = e '' (K : Set (E n)) := by rw [coe_smul]; rfl
  change e ⁻¹' _ = _
  rw [h,e.preimage_frontier,preimage_image_eq _ e.injective]

theorem dilate_surf (hc : 0 < c) (K : ConvexBody (E n)) :
    surf (c • K) = (ENNReal.ofReal (c^(n-1)) • surf K).map (fun x => c • x) := by
  let e := (LinearEquiv.smulOfNeZero ℝ (E n) c hc.ne').toContinuousLinearEquiv.toHomeomorph
  have he : ∀ S : Set (E n), c • (e ⁻¹' S) = S :=
    fun S => image_preimage_eq S e.surjective
  have hf : ∀ S : Set (E n), μHE[n-1] S = ENNReal.ofReal (c^(n-1)) * μHE[n-1] (e ⁻¹' S) := by
    intro S
    conv => lhs; rw [← he S,Measure.euclideanHausdorffMeasure_smul₀ _ hc.ne']
    rw [ENNReal.ofReal_pow hc.le,ENNReal.smul_def,ENNReal.coe_pow,
      ENNReal.coe_nnreal_eq,coe_nnNorm,Real.norm_of_nonneg hc.le,smul_eq_mul]
  ext S hs
  change surf (c • K) S = Measure.map e _ S
  rw [Measure.map_apply e.continuous.measurable hs,smul_apply,smul_eq_mul,
    surf,surf,Measure.restrict_apply hs,Measure.restrict_apply (e.continuous.measurable hs),hf,
    preimage_inter]
  rw [show e ⁻¹' frontier (↑(c • K) : Set (E n)) = _ from dilate_frontier hc K]

variable [NeZero n]

theorem dilate_normal (hn : 2 ≤ n) (hc : 0 < c) (hi : (interior (K : Set (E n))).Nonempty) :
    ∀ᵐ x ∂surf K, normal (c • K) (c • x) = normal K x := by
  filter_upwards [ae_unique hn hi,ae_frontier K] with x hx hf
  refine hx.unique ?_ (normal_spec hi hf)
  have hh := normal_spec (dilate_interior hc hi) ((Set.ext_iff.mp (dilate_frontier hc K) x).mpr hf)
  rw [isOuterNormal_iff] at hh ⊢
  refine ⟨hf,hh.2.1,?_⟩
  intro z hz
  have hv := hh.2.2 (c • z) ⟨z,hz,rfl⟩
  rwa [real_inner_smul_right,real_inner_smul_right,mul_le_mul_iff_right₀ hc] at hv

noncomputable def dilatePoint (c : ℝ) (z : U n × E n) : U n × E n := (z.1,c • z.2)

theorem dilate_joint (hn : 2 ≤ n) (hc : 0 < c) (hi : (interior (K : Set (E n))).Nonempty) :
    joint (c • K) = ENNReal.ofReal (c^(n-1)) • (joint K).map (dilatePoint c) := by
  have hd : Measurable (dilatePoint (n := n) c) := by unfold dilatePoint; fun_prop
  have hm := ae_pair hn (dilate_interior hc hi)
  rw [dilate_surf hc K] at hm
  rw [joint,joint,dilate_surf hc K,hm.map_map_of_aemeasurable
    (show Measurable (fun x : E n => c • x) by fun_prop).aemeasurable,
    hd.aemeasurable.map_map_of_aemeasurable (ae_pair hn hi),
    ← Measure.map_smul _ (hd.comp_aemeasurable (ae_pair hn hi))]
  apply Measure.map_congr
  filter_upwards [Measure.ae_smul_measure (dilate_normal hn hc hi) (ENNReal.ofReal (c^(n-1)))]
    with x hx
  exact Prod.ext hx rfl

end Dar.Boundary
