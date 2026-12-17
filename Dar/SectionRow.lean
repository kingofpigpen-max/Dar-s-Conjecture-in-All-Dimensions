module

public import Dar.SectionAverage

@[expose] public section

/-!
# The limiting horizontal row

Translated averages determine all horizontal differences of the limiting
gradient. The resulting linear map agrees on the horizontal space with
the compression of the original Hessian.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

namespace Dar.Sections

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {D : Set X} {f : X → ℝ} {G : X → X} {E : Submodule ℝ X}
  {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X} {α C : ℝ}

namespace Limit
variable [l.NeBot] {s : Scale l E D f G h L α C} {φ : X → ℝ} {g : X → E} (u : Limit s φ g)
include u

private theorem close {K : Set X} (hk : IsCompact K) (m : X → X) (hm : Continuous m)
    (ho : MapsTo m K (strip E α)) {ε : ℝ} (hε : 0 < ε) {b : E}
    (hb : ∀ x ∈ K, dist (g (m x)) b < ε) :
    ∀ᶠ i in l, ‖(∫ x in K, horizontal E G h L i (m x)) - volume.real K • b‖ ≤ 2*ε*volume.real K := by
  have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact (open_strip E α)).mp u.grad
    (m '' K) (image_subset_iff.mpr ho) (hk.image hm)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε,s.lip (hk.image hm)] with i hi hi'
  obtain ⟨_,hl⟩ := hi'
  have hc : ContinuousOn (fun x => horizontal E G h L i (m x)) K :=
    hl.continuousOn.comp hm.continuousOn (mapsTo_image _ _)
  rw [← setIntegral_const,← integral_sub (hc.integrableOn_compact hk)
    (integrableOn_const hk.measure_lt_top.ne)]
  apply norm_setIntegral_le_of_norm_le_const hk.measure_lt_top
  intro x hx
  rw [← dist_eq_norm]
  refine (dist_triangle_left _ _ (g (m x))).trans ?_
  have h₁ := hi _ (mem_image_of_mem _ hx)
  have h₂ := hb _ hx
  linarith

theorem shift (hmean : SmallMean D f (fderiv ℝ G) 0)
    (x) (hx : x ∈ strip E α) (v : E) :
    g (x+v.val) = g x + row E (fderiv ℝ G 0) v := by
  let b := row E (fderiv ℝ G 0) v
  let d := g (x+v.val) - (g x+b)
  by_contra hn
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let ε := ‖d‖ / 8
  have hε : 0 < ε := by unfold ε; positivity
  have hy := mem_strip_add hx v
  have hc := u.continuous.continuousAt ((open_strip E α).mem_nhds hx)
  have hc' := u.continuous.continuousAt ((open_strip E α).mem_nhds hy)
  have ht : Tendsto (fun z : X => z+v.val) (𝓝 x) (𝓝 (x+v.val)) :=
    (show Continuous (fun z : X => z+v.val) by fun_prop).tendsto _
  have he : ∀ᶠ y in 𝓝 x, y ∈ strip E α ∧ dist (g y) (g x) < ε ∧
      dist (g (y+v.val)) (g (x+v.val)) < ε :=
    ((open_strip E α).eventually_mem hx).and
      ((Metric.tendsto_nhds.mp hc ε hε).and (Metric.tendsto_nhds.mp (hc'.tendsto.comp ht) ε hε))
  obtain ⟨K,⟨hn,hk⟩,hk'⟩ := (compact_basis_nhds x).mem_iff.mp he
  have hpos : 0 < volume.real K := ENNReal.toReal_pos ((isOpen_interior.measure_pos volume ⟨x,mem_interior_iff_mem_nhds.mpr hn⟩).trans_le (measure_mono interior_subset)).ne'
    hk.measure_lt_top.ne
  have hK : K ⊆ strip E α := fun _ hy => (hk' hy).1
  have h₁ := u.close hk (fun y => y) continuous_id hK hε (b := g x) (fun _ hy => (hk' hy).2.1)
  have h₂ := u.close hk (fun y => y+v.val) (by fun_prop) (fun _ hy => mem_strip_add (hK hy) v)
    hε (b := g (x+v.val)) (fun _ hy => (hk' hy).2.2)
  have hr : ‖(0:E) - volume.real K • d‖ ≤ 2*ε*volume.real K + 2*ε*volume.real K := by
    apply le_of_tendsto (((s.shift_integral hk hK v hmean).sub_const (volume.real K • d)).norm)
    filter_upwards [h₁,h₂] with i hi hi'
    refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add hi' hi))
    congr 1
    unfold d b
    module
  rw [zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg hpos.le] at hr
  unfold ε at hr
  nlinarith only [hr,mul_pos hpos hd]

theorem linear_row (hmean : SmallMean D f (fderiv ℝ G) 0) :
    ∃ U : X →L[ℝ] E, U.comp E.subtypeL = row E (fderiv ℝ G 0) ∧ EqOn U g (strip E α) :=
  u.linear (u.shift hmean)

end Limit

theorem Scale.limit_row {u : Ultrafilter ι} (s : Scale (u : Filter ι) E D f G h L α C)
    (hm : SmallMean D f (fderiv ℝ G) 0) :
    ∃ U : X →L[ℝ] E, U.comp E.subtypeL = row E (fderiv ℝ G 0) ∧
      ∀ K : Set X, IsCompact K → K ⊆ strip E α →
        TendstoUniformlyOn (horizontal E G h L) U (u : Filter ι) K := by
  obtain ⟨φ,g,t⟩ := s.limit
  obtain ⟨U,hU,he⟩ := t.linear_row hm
  refine ⟨U,hU,fun K hk ho => ?_⟩
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact (open_strip E α)).mp
    (t.grad.congr_right he.symm) _ ho hk

end Dar.Sections
