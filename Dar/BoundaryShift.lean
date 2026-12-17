module

public import Dar.BoundaryLift

@[expose] public section

/-!
# The boundary measure without a distinguished origin
-/

open MeasureTheory Set Metric ConvexBody Convex TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary
open Competitor

variable {n : ℕ} [NeZero n] {K L : ConvexBody (E n)}

omit [NeZero n] in
theorem frontier_shift (K : ConvexBody (E n)) (z : E n) :
    (fun x => z + x) ⁻¹' frontier (↑(z +ᵥ K) : Set (E n)) =
      frontier (K : Set (E n)) := by
  let e := (IsometryEquiv.addLeft z).toHomeomorph
  have h : (↑(z +ᵥ K) : Set (E n)) = e '' (K : Set (E n)) := by rw [coe_vadd]; rfl
  change e ⁻¹' _ = _
  rw [h,e.preimage_frontier,preimage_image_eq _ e.injective]

omit [NeZero n] in
theorem surf_shift (K : ConvexBody (E n)) (z : E n) :
    MeasurePreserving (fun x => z + x) (surf K) (surf (z +ᵥ K)) := by
  have h : MeasurePreserving (fun x => z + x) (μHE[n-1] : Measure (E n)) μHE[n-1] :=
    (IsometryEquiv.addLeft z).measurePreserving_euclideanHausdorffMeasure (n-1)
  have he := h.restrict_preimage
    (isClosed_frontier (s := (↑(z +ᵥ K) : Set (E n)))).measurableSet
  rw [frontier_shift] at he
  exact he

omit [NeZero n] in
theorem normal_shift_iff (K : ConvexBody (E n)) (z x v : E n) :
    (z +ᵥ K).IsOuterNormal (z+x) v ↔ K.IsOuterNormal x v := by
  have he : z+x ∈ frontier (↑(z +ᵥ K) : Set (E n)) ↔ x ∈ frontier (K : Set (E n)) := by
    exact Set.ext_iff.mp (frontier_shift K z) x
  rw [isOuterNormal_iff,isOuterNormal_iff,he]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [coe_vadd]
  constructor
  · intro h y hy
    have := h _ ⟨y,hy,rfl⟩
    change ⟪v,z+y⟫ ≤ ⟪v,z+x⟫ at this
    simpa only [inner_add_right,add_le_add_iff_left] using this
  · rintro h _ ⟨y,hy,rfl⟩
    change ⟪v,z+y⟫ ≤ ⟪v,z+x⟫
    rw [inner_add_right,inner_add_right,add_le_add_iff_left]
    exact h y hy

omit [NeZero n] in
theorem ae_unique (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty) :
    ∀ᵐ x ∂surf K, ∃! u : U n, K.IsOuterNormal x u.val := by
  obtain ⟨z,hz⟩ := hK
  have hi : (0 : E n) ∈ interior (↑(-z +ᵥ K) : Set (E n)) := by
    rw [coe_vadd,interior_vadd]
    exact ⟨z,hz,neg_add_cancel z⟩
  have h := ae_unique_origin hn hi
  have hp := surf_shift K (-z)
  rw [← hp.map_eq] at h
  filter_upwards [ae_of_ae_map hp.measurable.aemeasurable h] with x hx
  simpa only [normal_shift_iff] using hx

theorem ae_shift (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty) (z : E n) :
    normal (z +ᵥ K) ∘ (z + ·) =ᵐ[surf K] normal K := by
  have hi : (interior (↑(z +ᵥ K) : Set (E n))).Nonempty := by
    rw [coe_vadd,interior_vadd]
    exact hK.image _
  filter_upwards [ae_unique hn hK,ae_frontier K] with x hx hx'
  exact hx.unique ((normal_shift_iff K z x _).mp
    (normal_spec hi ((Set.ext_iff.mp (frontier_shift K z) x).mpr hx'))) (normal_spec hK hx')

theorem ae_normal (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty) :
    AEMeasurable (normal K) (surf K) := by
  obtain ⟨z,hz⟩ := hK
  have hi : (0 : E n) ∈ interior (↑(-z +ᵥ K) : Set (E n)) := by
    rw [coe_vadd,interior_vadd]
    exact ⟨z,hz,neg_add_cancel z⟩
  exact ((ae_normal_origin hn hi).comp_quasiMeasurePreserving
    (surf_shift K (-z)).quasiMeasurePreserving).congr (ae_shift hn ⟨z,hz⟩ (-z))

theorem area_map (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty) :
    (surf K).map (normal K) = areaMeasure (n-1) K := by
  obtain ⟨z,hz⟩ := hK
  have hi : (0 : E n) ∈ interior (↑(-z +ᵥ K) : Set (E n)) := by
    rw [coe_vadd,interior_vadd]
    exact ⟨z,hz,neg_add_cancel z⟩
  have hp := surf_shift K (-z)
  have hm := ae_normal_origin hn hi
  have ha := area_map_origin hn hi
  rw [← hp.map_eq] at hm ha
  rw [hm.map_map_of_aemeasurable hp.measurable.aemeasurable,
    Measure.map_congr (ae_shift hn ⟨z,hz⟩ (-z)),areaMeasure_vadd] at ha
  exact ha

theorem surf_finite (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty) :
    IsFiniteMeasure (surf K) := by
  constructor
  have h := measure_lt_top (areaMeasure (n-1) K) univ
  rwa [← area_map hn hK,Measure.map_apply_of_aemeasurable (ae_normal hn hK)
    MeasurableSet.univ,preimage_univ] at h

theorem ae_pair (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty) :
    AEMeasurable (fun x => (normal K x,x)) (surf K) :=
  (ae_normal hn hK).prodMk aemeasurable_id

theorem joint_fst (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty) :
    (joint K).map Prod.fst = areaMeasure (n-1) K := by
  unfold joint
  rw [measurable_fst.aemeasurable.map_map_of_aemeasurable (ae_pair hn hK)]
  exact area_map hn hK

theorem joint_finite (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty) :
    IsFiniteMeasure (joint K) := by
  have := surf_finite hn hK
  unfold joint
  infer_instance

end Dar.Boundary
