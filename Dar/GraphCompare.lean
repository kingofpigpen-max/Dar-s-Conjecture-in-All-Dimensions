module

public import Dar.GraphVolume
public import Dar.SectionTransport

@[expose] public section

/-!
# Comparison of the measures on matched section graphs

The common vertical factor cancels in the comparison. Taking a
measurable cover in the target graph allows arbitrary subsets of
the matched parameter set.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} [NeZero j] {F : Frame n j} {K L Y : ConvexBody (E n)}
  {s δ C : ℝ} {A D : Set (U n)} {η : Measure (U n)}
  {f : U n × (ℝ × F.Vᗮ) → ℝ} {u : U n} {x y : ℝ × F.Vᗮ}

theorem Site.graphPoint_ac (h : Site F K L A δ) (hj : 2 ≤ j)
    (hs : 0 < s) (hk : K = Y+s • unitBall n) (hf : Site.Law F K L A η 0 f)
    (hm : MeasurableSet D) (hd : D ⊆ A) (hx : ∀ u ∈ D, x ∈ F.domain K L u)
    (hpos : ∀ u ∈ D, 0 < f (u,x)) :
    (η.restrict D).map (fun u => F.graphPoint K L u x) ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro T hT h₀
  let g := fun u => F.graphPoint K L u x
  let S := g ⁻¹' T ∩ D
  have hS : MeasurableSet S := (hT.preimage (F.measurable_graphPoint K L x)).inter hm
  have hsD : S ⊆ D := inter_subset_right
  have hsub : g '' S ⊆ T := by
    rintro _ ⟨u,hu,rfl⟩
    exact hu.1
  have hz := measure_mono_null hsub h₀
  change volume ((fun u => F.graphPoint K L u x) '' S) = 0 at hz
  have hg : Measurable (fun v => F.weight f x.1 (v,x.2)) :=
    (Frame.measurable_weight hf.meas x.1).comp (measurable_id.prodMk measurable_const)
  rw [h.volume_graphPoint hj hs hk hf hS (hsD.trans hd) (fun u hu => hx u (hsD hu)),
    lintegral_eq_zero_iff hg] at hz
  rw [Measure.map_apply (F.measurable_graphPoint K L x) hT,
    Measure.restrict_apply (hT.preimage (F.measurable_graphPoint K L x))]
  change η S = 0
  have hfalse : ∀ᵐ u ∂η.restrict S, False := by
    filter_upwards [hz,ae_restrict_mem hS] with v hv hv'
    have hp : 0 < F.weight f x.1 (v,x.2) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (F.direction_pos (h.positive _ (hd (hsD hv')))).2).ne'
        (ENNReal.ofReal_pos.mpr (hpos v (hsD hv'))).ne'
    exact hp.ne' hv
  simpa [ae_iff] using hfalse

private theorem volume_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {V : Type*}
    (g : V → E) (a : E) (S : Set V) :
    volume ((fun v => g v - a) '' S) = volume (g '' S) := by
  rw [← measure_vadd volume (-a) (g '' S)]
  congr 1
  rw [← image_vadd,image_image]
  simp only [vadd_eq_add,sub_eq_neg_add]

theorem Site.compare (h : Site F K L A δ) (hj : 2 ≤ j)
    (hs : 0 < s) (hk : K = Y+s • unitBall n) (hf : Site.Law F K L A η 0 f)
    (hm : MeasurableSet D) (hd : D ⊆ A)
    (hx : ∀ u ∈ D, x ∈ F.domain K L u) (hy : ∀ u ∈ D, y ∈ F.domain K L u)
    (hc : 0 ≤ C) (hbound : ∀ u ∈ D, f (u,x) ≤ C * f (u,y)) (u : U n) :
    Sections.Compare D (fun v => F.graphPoint K L v x - F.graphPoint K L u x)
      (fun v => F.graphPoint K L v y - F.graphPoint K L u y) := by
  refine ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,?_⟩
  intro S hS
  rw [volume_sub (fun v => F.graphPoint K L v x),volume_sub (fun v => F.graphPoint K L v y)]
  let g := fun v => F.graphPoint K L v y
  let T := D ∩ g ⁻¹' toMeasurable volume (g '' S)
  have hT : MeasurableSet T := hm.inter ((measurableSet_toMeasurable _ _).preimage
    (F.measurable_graphPoint K L y))
  have ht : T ⊆ D := inter_subset_left
  have hst : S ⊆ T := fun v hv => ⟨hS hv,subset_toMeasurable _ _ (mem_image_of_mem g hv)⟩
  have hle : volume (g '' T) ≤ volume (g '' S) := by
    rw [← measure_toMeasurable (g '' S)]
    apply measure_mono
    rintro _ ⟨v,hv,rfl⟩
    exact hv.2
  refine (measure_mono (Set.image_mono hst)).trans
    (le_trans ?_ (mul_le_mul_right hle _))
  change volume ((fun v => F.graphPoint K L v x) '' T) ≤
    ENNReal.ofReal C * volume ((fun v => F.graphPoint K L v y) '' T)
  rw [h.volume_graphPoint hj hs hk hf hT (ht.trans hd) (fun v hv => hx v (ht hv)),
    h.volume_graphPoint hj hs hk hf hT (ht.trans hd) (fun v hv => hy v (ht hv))]
  have hg : Measurable (fun v => F.weight f y.1 (v,y.2)) :=
    (Frame.measurable_weight hf.meas y.1).comp (measurable_id.prodMk measurable_const)
  rw [← lintegral_const_mul _ hg]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hT] with v hv
  have hb := ENNReal.ofReal_le_ofReal (hbound v (ht hv))
  rw [ENNReal.ofReal_mul hc] at hb
  simp only [Frame.weight]
  rw [mul_left_comm]
  exact mul_le_mul_right hb _

end Dar.Boundary.Chart
