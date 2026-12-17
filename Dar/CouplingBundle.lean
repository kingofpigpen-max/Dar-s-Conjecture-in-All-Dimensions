module

public import Dar.BoundaryRegular
public import Dar.DisintegrationPlan

@[expose] public section

/-!
# Normal bundles for the boundary decomposition

The normal and the position take values in a common compact space.
Indeed, each summand is contained in the sum. The supporting point
of the enlarged sum belongs to the same space after subtraction of
the radius times the unit normal.
-/

open MeasureTheory Set ConvexBody
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary
open Competitor Perturbed

variable {n : ℕ} {K : ConvexBody (E n)}

/-- The pairs of supporting directions and points of K. -/
def bundle (K : ConvexBody (E n)) : Set (U n × E n) :=
  {z | z.2 ∈ K ∧ ⟪z.2,z.1.val⟫ = h K z.1}

theorem bundle_closed (K : ConvexBody (E n)) : IsClosed (bundle K) :=
  (K.isClosed.preimage continuous_snd).inter
    (isClosed_eq (by fun_prop : Continuous (fun z : U n × E n => ⟪z.2,z.1.val⟫))
      ((Convex.continuous_innerSupportFun_sphere K).comp continuous_fst))

theorem joint_bundle [NeZero n] (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty) :
    ∀ᵐ z ∂joint K, z ∈ bundle K := by
  rw [joint]
  apply (ae_map_iff (ae_pair hn hK) (bundle_closed K).measurableSet).mpr
  filter_upwards [ae_frontier K] with x hx
  have hv := normal_spec hK hx
  refine ⟨hv.mem, le_antisymm (K.inner_le_innerSupportFun _ hv.mem) ?_⟩
  apply innerSupportFun_le_iff.mpr
  intro y hy
  change ⟪y,(normal K x).val⟫ ≤ ⟪x,(normal K x).val⟫
  rw [real_inner_comm (normal K x).val y, real_inner_comm (normal K x).val x]
  exact hv.inner_le hy

/-- Remove the displacement of a supporting point due to the
regularizing ball. -/
noncomputable def unshift (s : ℝ) (z : U n × E n) : U n × E n :=
  (z.1, z.2 - s • z.1.val)

theorem continuous_unshift (s : ℝ) : Continuous (unshift (n := n) s) := by
  unfold unshift
  fun_prop

theorem unshift_bundle {D : ConvexBody (E n)} {ε : ℝ} {z : U n × E n}
    (hz : z ∈ bundle (Z ε D)) : unshift (σ ε D) z ∈ bundle D := by
  let s := σ ε D
  have hs : 0 ≤ s := mul_nonneg (sq_nonneg _) (width_nonneg D)
  have hu := mem_sphere_zero_iff_norm.mp z.1.property
  have hm : z.2 ∈ (↑(D + s • unitBall n) : Set (E n)) := hz.1
  rw [coe_add, coe_smul, coe_unitBall] at hm
  obtain ⟨x, hx, _, ⟨v, hv, rfl⟩, he⟩ := hm
  change x + s • v = z.2 at he
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  have hh : ⟪x + s • v,z.1.val⟫ = (D + s • unitBall n).innerSupportFun z.1.val :=
    he.symm ▸ hz.2
  rw [innerSupportFun_add, innerSupportFun_smul hs, innerSupportFun_unitBall, hu, mul_one,
    inner_add_left] at hh
  have hnorm : ‖s • v‖ ≤ s := by
    rw [norm_smul, Real.norm_of_nonneg hs]
    exact mul_le_of_le_one_right hs hv
  have he' : s • v = s • z.1.val := by
    have hle : s ≤ ⟪s • v,z.1.val⟫ := by
      linarith only [hh, D.inner_le_innerSupportFun z.1.val hx]
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul s z.1.val,
      Real.norm_of_nonneg hs, hu, mul_one]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hnorm 2,
      mul_le_mul_of_nonneg_left hle hs]
  rw [he', real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hh
  change z.2 - s • z.1.val ∈ D ∧ ⟪z.2 - s • z.1.val,z.1.val⟫ = D.innerSupportFun z.1.val
  rw [←he, he', add_sub_cancel_right]
  exact ⟨hx, by linarith only [hh]⟩

namespace RegularPair

variable [NeZero n] {K₀ L₀ : ConvexBody (E n)} {w ε : ℝ} (P : RegularPair w ε K₀ L₀)

theorem originK : (0 : E n) ∈ interior (P.K : Set (E n)) :=
  interior_mono (P.inter.subset.trans inter_subset_left) P.contacts.inside

theorem originL : (0 : E n) ∈ interior (P.L : Set (E n)) :=
  interior_mono (P.inter.subset.trans inter_subset_right) P.contacts.inside

theorem left_in_sum : P.K ≤ P.K + P.L := by
  intro x hx
  change x ∈ (↑(P.K + P.L) : Set (E n))
  rw [coe_add]
  exact ⟨x, hx, 0, interior_subset P.originL, add_zero x⟩

theorem right_in_sum : P.L ≤ P.K + P.L := by
  intro x hx
  change x ∈ (↑(P.K + P.L) : Set (E n))
  rw [coe_add]
  exact ⟨0, interior_subset P.originK, x, hx, zero_add x⟩

theorem contact_left_bundle (hn : 2 ≤ n) :
    ∀ᵐ z ∂P.ρ, z ∈ bundle P.C ∧ z ∈ bundle P.K := by
  have hle : P.ρ ≤ joint P.C := P.split.symm ▸ (Measure.le_add_right le_rfl)
  filter_upwards [(ae_mono hle) (joint_bundle hn ⟨0,P.contacts.inside⟩),
    ae_of_ae_map measurable_fst.aemeasurable P.contacts.left] with z hz he
  exact ⟨hz, (P.inter.subset hz.1).1, hz.2.trans he⟩

theorem contact_right_bundle (hn : 2 ≤ n) :
    ∀ᵐ z ∂P.ξ, z ∈ bundle P.C ∧ z ∈ bundle P.L := by
  have hle : P.ξ ≤ joint P.C := P.split.symm ▸ (Measure.le_add_left le_rfl)
  filter_upwards [(ae_mono hle) (joint_bundle hn ⟨0,P.contacts.inside⟩),
    ae_of_ae_map measurable_fst.aemeasurable P.contacts.right] with z hz he
  exact ⟨hz, (P.inter.subset hz.1).2, hz.2.trans he⟩

theorem sum_bundle (hn : 2 ≤ n) :
    ∀ᵐ z ∂(joint (Z ε (P.K+P.L))).map (unshift (σ ε (P.K+P.L))),
      z ∈ bundle (P.K+P.L) ∧ (z.1,z.2 + σ ε (P.K+P.L) • z.1.val) ∈ bundle (Z ε (P.K+P.L)) := by
  have hc := continuous_unshift (n := n) (σ ε (P.K+P.L))
  have hm : Continuous (fun z : U n × E n => (z.1,z.2 + σ ε (P.K+P.L) • z.1.val)) := by fun_prop
  apply (ae_map_iff hc.measurable.aemeasurable ((bundle_closed _).measurableSet.inter
    (hm.measurable (bundle_closed _).measurableSet))).mpr
  filter_upwards [joint_bundle hn ⟨0,interior_Z_sum P.originK P.originL ε⟩] with z hz
  exact ⟨unshift_bundle hz, by simpa [unshift] using hz⟩

end RegularPair
end Dar.Boundary
