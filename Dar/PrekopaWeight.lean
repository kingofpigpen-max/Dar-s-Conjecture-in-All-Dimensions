module

public import Dar.PrekopaRegular

@[expose] public section

/-!
# Coordinate changes and comparison of regular weights
-/

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Dar.Prekopa.Weight

variable {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {g : X → Operator E}

theorem reindex [NormedAddCommGroup Y] [NormedSpace ℝ Y] (h : Weight O g) (e : Y ≃L[ℝ] X) :
    Weight (e ⁻¹' O) (g ∘ e) := by
  obtain ⟨D,H,h⟩ := h
  refine ⟨fun y d => D (e y) (e d),fun y d v => H (e y) (e d) (e v),
    h.isOpen.preimage e.continuous,h.convex.linear_preimage e.toLinearEquiv.toLinearMap,?_,
    h.cont.comp e.continuous,fun d => (h.first (e d)).comp e.continuous,
    fun d v => (h.second (e d) (e v)).comp e.continuous,?_,?_,
    fun x hx => (h.nakano (e x) hx).restrict e,?_⟩
  · change IsCompact (closure (e.toHomeomorph ⁻¹' O))
    rw [← e.toHomeomorph.preimage_closure]
    exact e.toHomeomorph.isCompact_preimage.mpr h.compact
  · intro x d s
    simpa only [Function.comp_def,map_add,map_smul] using h.diff (e x) (e d) s
  · intro x d v s
    simpa only [map_add,map_smul] using h.diff2 (e x) (e d) (e v) s
  · intro x hx
    obtain ⟨hg,hd,hh⟩ := h.zero (e x) hx
    exact ⟨hg,funext fun d => by rw [hd]; rfl,funext fun d => funext fun v => by rw [hh]; rfl⟩

theorem continuous (h : Weight O g) : Continuous g := by
  obtain ⟨_,_,h⟩ := h
  exact h.cont

theorem support (h : Weight O g) : Function.support g ⊆ O := by
  obtain ⟨_,_,h⟩ := h
  exact fun x hx => Classical.byContradiction fun ho => hx (h.zero x ho).1

theorem compact (h : Weight O g) : IsCompact (closure O) := by
  obtain ⟨_,_,h⟩ := h
  exact h.compact

theorem fiber_integrable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {O : Set (X × Y)} {g : X × Y → Operator E} (h : Weight O g) (x : X) :
    Integrable (fun y => g (x,y)) μ := by
  have hc : Continuous (fun y => g (x,y)) := h.continuous.comp (continuous_const.prodMk continuous_id)
  exact hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (h.compact.image continuous_snd)
      (fun y hy => ⟨(x,y),subset_closure (h.support hy),rfl⟩))

theorem comparison [FiniteDimensional ℝ E] (h : Weight O g) {x y : X}
    (hx : x ∈ O) (hy : y ∈ O) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (v : E) :
    GeometricMean.mean p (fun z => ⟪g x z,z⟫) (fun z => ⟪g y z,z⟫) v ≤
      ⟪g ((1-p) • x + p • y) v,v⟫ := by
  obtain ⟨D,H,h⟩ := h
  let d := y-x
  let f := fun t : ℝ => x + t • d
  have he (t) : f t = (1-t) • x + t • y := by
    simp only [f,d,sub_smul,one_smul,smul_sub]
    abel
  have hmem (t) (ht : t ∈ Icc (0:ℝ) 1) : f t ∈ O := by
    rw [he]
    exact h.convex hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hn (t) (ht : t ∈ Icc (0:ℝ) 1) := h.nakano _ (hmem t ht)
  have hh : PositivePath (g ∘ f) (fun t => D (f t) d) (fun t => H (f t) d d) := by
    refine ⟨(h.cont.comp (show Continuous f from by unfold f; fun_prop)).continuousOn,
      fun t ht => (hn t ht).positive,fun t ht => (hn t ht).definite,
      fun t _ => h.diff x d t,fun t _ => h.diff2 x d d t,
      fun t ht => (hn t (Ioo_subset_Icc_self ht)).symm d,?_⟩
    intro t ht z
    have hz := hn t (Ioo_subset_Icc_self ht)
    have hw := hz.definite.inverse_apply (D (f t) d z)
    exact ⟨_,hw,hz.one d z _ hw⟩
  simpa only [Function.comp_apply,he,sub_zero,one_smul,zero_smul,add_zero,
    sub_self,zero_add] using hh.segment hp v

end Dar.Prekopa.Weight
