module

public import Dar.ActionCompact
public import Dar.RayEnergy
public import Dar.IntersectionPatch
public import Dar.AnnulusFormula

@[expose] public section

/-!
# A nonnegative boundary density for the action

Restrict a continuous extension of the normal field to the prescribed
compact set of directions. The absolute value only affects points
outside the set of full surface measure where curvature is positive.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}

variable {D : Set (U n)} {ω : U n → Blade n k}

theorem boundary_density (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (hD : IsCompact D)
    (hω : Continuous ω) (u₀ : U n) :
    ∃ g : E n → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g (surf K) ∧
      (∫ x, g x ∂surf K) = action K Y (fun _ => 1) D ω ∧
      ∀ x ∈ frontier (K : Set (E n)), normal K x ∈ D →
        ⟪curvature Y k x (ω (normal K x)),ω (normal K x)⟫ ≤ g x := by
  have hi' : (interior (K : Set (E n))).Nonempty := ⟨0,hi⟩
  obtain ⟨ρ,hρ,heρ⟩ := (MeasurableEmbedding.subtype_coe
    (show MeasurableSet (sphere (0:E n) 1) from isClosed_sphere.measurableSet)).exists_measurable_extend
    measurable_id (fun _ => ⟨u₀⟩)
  let w (z : U n × E n) := (1:ℝ) * ⟪curvature Y k z.2 (ω z.1),ω z.1⟫
  let V : Set (U n × E n) := Prod.fst ⁻¹' D
  have hfst : Measurable (Prod.fst : U n × E n → U n) := measurable_fst
  have hV : MeasurableSet V := hD.measurableSet.preimage hfst
  let f := V.indicator w
  have hm : Measurable f := by
    let G := fun z : U n × (E n →L[ℝ] E n) =>
      (1:ℝ) * ⟪(exteriorPower.map k z.2.toLinearMap).toContinuousLinearMap (ω z.1),ω z.1⟫
    have hG : Continuous G := continuous_const.mul
      ((((continuous_exteriorPower (V:=E n) k).comp continuous_snd).clm_apply
        (hω.comp continuous_fst)).inner (hω.comp continuous_fst))
    exact (hG.measurable.comp (hfst.prodMk ((measurable_shape Y).comp measurable_snd))).indicator hV
  have hh : Integrable f (joint K) :=
    (action_integrable hn hs he hi' continuous_const hω).indicator hV
  let g := fun x => f (ρ (rollingNormal Y s x),x)
  have hg : Measurable g :=
    hm.comp ((hρ.comp (rollingNormal_lipschitz Y s).continuous.measurable).prodMk measurable_id)
  have hg' (x) (hx : x ∈ frontier (K : Set (E n))) : g x = f (normal K x,x) := by
    have h₁ : rollingNormal Y s x = (normal K x).val := by
      subst K
      exact rollingNormal_on_frontier hs hi' hx
    have h₂ : ρ (normal K x).val = normal K x := congrFun heρ _
    unfold g
    rw [h₁,h₂]
  have hpos : ∀ᵐ z ∂joint K, 0 ≤ f z := by
    have hp : ∀ᵐ z ∂joint K, (curvature Y k z.2).IsPositive := by
      subst K
      exact curvature_positive_ae_joint hn hs hi' k
    filter_upwards [hp] with z hz
    by_cases hv : z ∈ V
    · rw [show f z = w z from indicator_of_mem hv w]
      simp only [w,one_mul]
      exact hz.2 _
    · exact le_of_eq (indicator_of_notMem hv w).symm
  have heq : (fun x => |g x|) =ᵐ[surf K] fun x => f (normal K x,x) := by
    filter_upwards [ae_frontier K,ae_of_ae_map (ae_pair hn hi') hpos] with x hx hp
    rw [hg' x hx,abs_of_nonneg hp]
  refine ⟨fun x => |g x|,by simpa only [Real.norm_eq_abs] using hg.norm,fun x => abs_nonneg (g x),?_,?_,?_⟩
  · rw [joint,integrable_map_measure hm.aestronglyMeasurable (ae_pair hn hi')] at hh
    exact hh.congr heq.symm
  · rw [integral_congr_ae heq,action,← integral_indicator hV,joint,
      integral_map (ae_pair hn hi') hm.aestronglyMeasurable]
  · intro x hx hu
    dsimp only
    rw [hg' x hx,show f (normal K x,x) = _ from indicator_of_mem
      (show (normal K x,x) ∈ V from hu) w]
    simp only [w,one_mul]
    exact le_abs_self _

end
end Dar.Boundary.Smoothing
