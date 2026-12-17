module

public import Dar.GraphRetract
public import Dar.ConeChange

@[expose] public section

/-!
# The measure carried by a vertical prism

Under vertical projection, volume on a unit prism becomes surface
area times the positive vertical component of the normal. This
identity also transfers almost-everywhere differential formulas.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n : ℕ} {K : ConvexBody (E n)} {e : U n} {S D : Set (E n)} {δ : ℝ}

theorem Upper.foot_preimage (h : Upper K e S) (D : Set (E n)) :
    footPoint e S ⁻¹' D ∩ prism e S = prism e (D ∩ S) := by
  ext z
  constructor
  · rintro ⟨hz,x,hx,r,hr,rfl⟩
    exact ⟨x,⟨(h.foot_eq hx r) ▸ hz,hx⟩,r,hr,rfl⟩
  · rintro ⟨x,⟨hx',hx⟩,r,hr,rfl⟩
    exact ⟨show footPoint e S (x+r • e.val) ∈ D by rw [h.foot_eq hx r]; exact hx',
      x,hx,r,hr,rfl⟩

theorem Steep.foot_measurable (h : Steep K e S δ) (hδ : 0 < δ) (hs : MeasurableSet S) :
    AEMeasurable (footPoint e S) (volume.restrict (prism e S)) :=
  ((h.lip hδ).continuousOn.mono prism_subset).aemeasurable ((h.upper hδ).prism_measurable hs)

theorem measure_jacobian {g : E n → E n} {G : E n → E n →L[ℝ] E n} {c : ℝ≥0}
    (hs : MeasurableSet S) (hi : InjOn g S) (hl : LipschitzOnWith c g S)
    (hd : ∀ᵐ x ∂volume.restrict S, HasFDerivWithinAt g (G x) S x) :
    volume (g '' S) = ∫⁻ x in S, ENNReal.ofReal |(G x).det| := by
  let A := {x | ¬HasFDerivWithinAt g (G x) S x}
  have hz : volume (A ∩ S) = 0 := by
    rw [ae_iff,Measure.restrict_apply' hs] at hd
    exact hd
  obtain ⟨N,hN,hm,hN₀⟩ := exists_measurable_superset_of_null hz
  have hd' : ∀ x ∈ S \ N, HasFDerivWithinAt g (G x) (S \ N) x := by
    intro x hx
    have h : HasFDerivWithinAt g (G x) S x := of_not_not fun hn => hx.2 (hN ⟨hn,hx.1⟩)
    exact h.mono sdiff_subset
  have he : S \ N =ᵐ[volume] S := by
    filter_upwards [show ∀ᵐ x ∂volume, x ∉ N by simpa [ae_iff] using hN₀] with x hx
    exact and_iff_left hx
  have hz' := (hl.mono (inter_subset_left (s := S) (t := N))).addHaar_image_eq_zero
    volume volume le_rfl (measure_mono_null inter_subset_right hN₀)
  have he' : g '' (S \ N) =ᵐ[volume] g '' S := by
    filter_upwards [show ∀ᵐ y ∂volume, y ∉ g '' (S ∩ N) by rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hz'] with y hy
    refine ⟨fun h => Set.image_mono sdiff_subset h,?_⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨x,⟨hx,fun hn => hy ⟨x,⟨hx,hn⟩,rfl⟩⟩,rfl⟩
  rw [← measure_congr he',← Measure.restrict_congr_set he]
  exact (lintegral_abs_det_fderiv_eq_addHaar_image volume (hs.diff hm) hd' (hi.mono sdiff_subset)).symm

variable [NeZero n]

theorem Steep.foot_measure (h : Steep K e S δ) (hδ : 0 < δ) (hs : MeasurableSet S)
    (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty) (hr : Regular K) :
    (volume.restrict (prism e S)).map (footPoint e S) =
      ((surf K).restrict S).withDensity (fun x => ENNReal.ofReal ⟪(normal K x).val,e.val⟫) := by
  have hu := h.upper hδ
  let := surf_finite hn hi
  ext D hD
  have h₁ : Upper K e (D ∩ S) := fun _ hx => hu hx.2
  have h₂ := hD.inter hs
  have hv : volume (project e '' (D ∩ S)) ≠ ∞ :=
    ((measure_mono (Set.image_mono (h₁.frontier.trans K.isClosed.frontier_subset))).trans_lt
      ((K.isCompact.image (project e).continuous).measure_lt_top)).ne
  have hm : Integrable (fun x => ⟪(normal K x).val,e.val⟫) (surf K) := by
    have hg := (show Continuous (fun u : U n => ⟪u.val,e.val⟫) by fun_prop).measurable
    apply Integrable.of_bound (hg.comp_aemeasurable (ae_normal hn hi)).aestronglyMeasurable 1
    filter_upwards with x
    simpa [mem_sphere_zero_iff_norm.mp (normal K x).property,mem_sphere_zero_iff_norm.mp e.property]
      using norm_inner_le_norm (𝕜 := ℝ) (normal K x).val e.val
  rw [Measure.map_apply_of_aemeasurable (h.foot_measurable hδ hs) hD,
    Measure.restrict_apply' (hu.prism_measurable hs),hu.foot_preimage,
    h₁.volume_prism h₂,← ENNReal.ofReal_toReal hv,← Measure.real_def,
    h₁.projection hn hr hi h₂,withDensity_apply _ hD,Measure.restrict_restrict hD]
  apply ofReal_integral_eq_lintegral_ofReal hm.integrableOn
  filter_upwards [ae_restrict_mem h₂] with x hx
  obtain ⟨u,hx,hp⟩ := h₁ hx
  change 0 ≤ ⟪(normal K x).val,e.val⟫
  rw [hr.normal_eq hi hx]
  exact hp.le

theorem Steep.foot_ae (h : Steep K e S δ) (hδ : 0 < δ) (hs : MeasurableSet S)
    (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty) (hr : Regular K)
    {p : E n → Prop} (hp : ∀ᵐ x ∂surf K, p x) :
    ∀ᵐ z ∂volume.restrict (prism e S), p (footPoint e S z) := by
  apply ae_of_ae_map (h.foot_measurable hδ hs)
  rw [h.foot_measure hδ hs hn hi hr]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae hp)

theorem Steep.foot_integral (h : Steep K e S δ) (hδ : 0 < δ) (hs : MeasurableSet S)
    (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty) (hr : Regular K)
    {g : E n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z in prism e S, g (footPoint e S z)) =
      ∫⁻ x in S, ENNReal.ofReal ⟪(normal K x).val,e.val⟫ * g x ∂surf K := by
  rw [← lintegral_map' hg.aemeasurable (h.foot_measurable hδ hs),
    h.foot_measure hδ hs hn hi hr]
  have hm : AEMeasurable (fun x => ENNReal.ofReal ⟪(normal K x).val,e.val⟫) (surf K) :=
    (show Continuous (fun u : U n => ⟪u.val,e.val⟫) by fun_prop).measurable.ennreal_ofReal.comp_aemeasurable
      (ae_normal hn hi)
  exact lintegral_withDensity_eq_lintegral_mul₀ hm.restrict hg.aemeasurable

end Dar.Boundary.Chart
