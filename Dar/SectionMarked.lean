module

public import Dar.SectionJacobian

@[expose] public section

/-!
# Coordinates on the weighted normal bundle

The pushforward records the common normal and the transverse
coordinate. At a normal with full projected face the measure is
concentrated on the interior of that projection.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart.Frame
open Competitor

variable {n j : ℕ} {F : Frame n j} {K Y : ConvexBody (E n)}
  {s t δ : ℝ} {A D : Set (U n)} {u : U n} {x : E n}

theorem index_interior (h : (interior (F.foot K u)).Nonempty)
    (hx : x ∈ intrinsicInterior ℝ (exposed K u)) :
    F.index x ∈ interior (F.foot K u) := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨y,hy,rfl⟩ := (show v ∈ F.index '' exposed K u from interior_subset hv)
  have hw : x-y ∈ (affineSpan ℝ (exposed K u)).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan _ _ (intrinsicInterior_subset hx))
      (subset_affineSpan _ _ hy)
  obtain ⟨r,hr,hr'⟩ := (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior
    hx hw).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  change 0 < r at hr'
  have hz := (F.convex_foot K u).combo_interior_self_mem_interior hv
    (show F.index (x+r • (x-y)) ∈ F.foot K u from ⟨_,hr,rfl⟩)
    (show 0 < r/(1+r) by positivity) (show 0 ≤ 1/(1+r) by positivity)
    (by field_simp; ring)
  have he : (r/(1+r)) • y + (1/(1+r)) • (x + r • (x-y)) = x := by
    apply smul_right_injective (E n) (show (1+r) ≠ 0 by positivity)
    dsimp only
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ (by positivity : 1+r ≠ 0),
      mul_div_cancel₀ _ (by positivity : 1+r ≠ 0),one_smul]
    module
  rw [← map_smul,← map_smul,← map_add,he] at hz
  exact hz

variable [NeZero n]

noncomputable def marked (F : Frame n j) (K Y : ConvexBody (E n)) (A : Set (U n)) (t : ℝ) :=
  (((joint K).restrict (Prod.fst ⁻¹' A)).withDensity (F.jacobian Y t)).map F.mark

theorem marked_finite (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (ha : MeasurableSet A) (he : ∀ u ∈ A, δ ≤ ⟪u.val,F.axis.val⟫)
    (hδ : 0 < δ) (t : ℝ) : IsFiniteMeasure (F.marked K Y A t) := by
  obtain ⟨b,hb⟩ := F.jacobian_bound Y t hs hδ
  have := joint_finite hn hi
  constructor
  rw [marked,Measure.map_apply F.measurable_mark MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  have hu : ∀ᵐ z ∂(joint K).restrict (Prod.fst ⁻¹' A), F.jacobian Y t z ≤ ENNReal.ofReal b := by
    filter_upwards [ae_restrict_mem (ha.preimage measurable_fst),
      ae_restrict_of_ae (intrinsic_exposed_ae_joint hn hi hs hk)] with z hz hx
    have hz' : z ∈ bundle K := show z.2 ∈ exposed K z.1 from intrinsicInterior_subset hx
    rw [hk] at hz'
    exact hb z hz' (he z.1 hz)
  apply (lintegral_mono_ae hu).trans_lt
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem marked_inside (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (ha : MeasurableSet A) (hf : ∀ u ∈ A, (interior (F.foot K u)).Nonempty)
    (t : ℝ) :
    ∀ᵐ z ∂F.marked K Y A t, z.1 ∈ A ∧ z.2 ∈ interior (F.foot K z.1) := by
  unfold marked
  apply (ae_map_iff F.measurable_mark.aemeasurable
    ((ha.preimage measurable_fst).inter (F.measurable_interior K))).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem (ha.preimage measurable_fst),
    ae_restrict_of_ae (intrinsic_exposed_ae_joint hn hi hs hk)] with z hz hx
  exact ⟨hz,index_interior (hf z.1 hz) hx⟩

variable [NeZero j]

theorem marked_rect (hn : 2 ≤ n) (hj : 2 ≤ j) (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 < s) (hk : K = Y+s • unitBall n) (ht : 0 ≤ t)
    (he : ∀ u ∈ A, δ ≤ ⟪u.val,F.axis.val⟫) (hδ : 0 < δ) (hd : InjOn F.direction A)
    (hD : MeasurableSet D) (hA : D ⊆ A) {B : Set F.Vᗮ} (hB : MeasurableSet B) :
    F.marked K Y A t (D ×ˢ B) =
      ∫⁻ q in B, mass (F.body K q + t • unitBall j) F.vertical (F.represented K D q) := by
  have hm := (hD.prod hB).preimage F.measurable_mark
  have hsub : F.mark ⁻¹' (D ×ˢ B) ⊆ Prod.fst ⁻¹' A := fun _ hz => hA hz.1
  rw [marked,Measure.map_apply F.measurable_mark (hD.prod hB),withDensity_apply _ hm,
    Measure.restrict_restrict hm,inter_eq_self_of_subset_left hsub,joint,
    Measure.restrict_map_of_aemeasurable (ae_pair hn hi) hm,
    lintegral_map' (F.measurable_jacobian Y t).aemeasurable (ae_pair hn hi).restrict,
    ← ball_disintegrate hn hj hi hs hk ht hD hB (fun u hu => he u (hA hu)) hδ (hd.mono hA)]
  have hr : Regular K := hk.symm ▸ regular_parallel _ hs
  have h' : ((fun x => (normal K x,x)) ⁻¹' F.mark ⁻¹' (D ×ˢ B)) =ᵐ[surf K]
      patch K D ∩ F.index ⁻¹' B := by
    rw [hr.patch_eq hi]
    filter_upwards [ae_frontier K] with x hx
    change normal K x ∈ D ∧ F.index x ∈ B ↔
      (x ∈ frontier (K : Set (E n)) ∧ normal K x ∈ D) ∧ F.index x ∈ B
    simp only [hx,true_and]
  rw [Measure.restrict_congr_set h']
  rfl

end Dar.Boundary.Chart.Frame
