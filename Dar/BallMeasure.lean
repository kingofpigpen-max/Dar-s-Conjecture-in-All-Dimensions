module

public import Dar.NormalBall
public import Dar.ScaleContacts

@[expose] public section

/-!
# The weighted energy on the boundary of a ball

The joint measure is supported on the graph of the radial dilation.
Its first marginal is the spherical measure times the radius raised
to the dimension of the sphere.
-/

open MeasureTheory Set ConvexBody Filter Topology TopologicalSpace TauCeti
open scoped Pointwise RealInnerProductSpace ENNReal Manifold

namespace Dar.Boundary
open Competitor Vanishing

variable {n k : ℕ} [NeZero n] {t : ℝ}

theorem full_ball (n : ℕ) (ht : 0 < t) :
    (interior (↑(t • unitBall n) : Set (E n))).Nonempty := by
  rw [coe_smul,interior_smul₀ ht.ne']
  exact ⟨_,0,zero_mem_interior_unitBall n,rfl⟩

noncomputable def radialGraph (t : ℝ) (u : U n) : U n × E n := (u,t • u.val)

theorem radialGraph_embedding (n : ℕ) (t : ℝ) :
    MeasurableEmbedding (radialGraph (n := n) t) := by
  have hc : Continuous (radialGraph (n := n) t) := by unfold radialGraph; fun_prop
  exact (hc.isClosedEmbedding (fun _ _ h => congrArg Prod.fst h)).measurableEmbedding

theorem ball_joint (hn : 2 ≤ n) (ht : 0 < t) :
    joint (t • unitBall n) = ENNReal.ofReal (t^(n-1)) •
      (volume : Measure (E n)).toSphere.map (radialGraph t) := by
  have hi := full_ball n ht
  have hm : (joint (t • unitBall n)).map Prod.fst =
      ENNReal.ofReal (t^(n-1)) • (volume : Measure (E n)).toSphere := by
    rw [joint_fst hn hi,Cut.areaMeasure_smul (by omega) _ ht,areaMeasure_unitBall (by omega)]
  rw [← Measure.map_smul _ (radialGraph_embedding n t).measurable.aemeasurable,← hm,Measure.map_map (radialGraph_embedding n t).measurable measurable_fst]
  refine Measure.map_id.symm.trans ?_
  apply Measure.map_congr
  filter_upwards [joint_bundle hn hi] with z hz
  have he : z.2 = nearest 0 z.2 + t • z.1.val :=
    (parallel_point (Y := 0) ht.le (by rwa [zero_add])).1
  rw [show nearest (0 : ConvexBody (E n)) z.2 = 0 from nearest_mem 0 z.2,zero_add] at he
  exact Prod.ext rfl he
variable [Fact (Module.finrank ℝ (E n) = n-1+1)] {D : Opens (U n)}

theorem ball_integral (hn : 2 ≤ n) (ht : 0 < t)
    {S : Set (U n)} (hS : MeasurableSet S) (hsub : S ⊆ D)
    (η : closedForms (𝓡 (n-1)) D k) (q : U n → ℝ) :
    (∫ z in Prod.fst ⁻¹' S, q z.1 *
        ⟪curvature 0 k z.2 (normalVector η z.1),normalVector η z.1⟫
        ∂joint (t • unitBall n)) =
      (t^(n-1) * (t^k)⁻¹) * ∫ u in S, q u * ‖normalVector η u‖^2
        ∂(volume : Measure (E n)).toSphere := by
  rw [ball_joint hn ht,Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg ht.le _),smul_eq_mul,
    (radialGraph_embedding n t).setIntegral_map,mul_assoc]
  apply congrArg (t^(n-1) * ·)
  rw [← integral_const_mul]
  rw [show radialGraph t ⁻¹' Prod.fst ⁻¹' S = S from rfl]
  apply setIntegral_congr_fun hS
  intro u hu
  dsimp only [radialGraph]
  rw [ball_energy η (hsub hu) ht]
  ring

end Dar.Boundary
