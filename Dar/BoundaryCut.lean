module

public import Dar.BoundaryShift
public import Dar.OldContinuity

@[expose] public section

/-!
# Splitting the measure of points and normals

Off the cutting plane a cap inherits the normal of the original body.
The two inherited measures have disjoint base regions. Their total mass
is the full surface area by the ordinary area measure splitting.
-/

open MeasureTheory Set Metric ConvexBody Convex TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary
open Competitor

variable {n : ℕ} [NeZero n] {K L : ConvexBody (E n)}

open Cut

noncomputable def inherited (K : ConvexBody (E n)) (u : U n) :=
  (joint K).restrict (Prod.fst ⁻¹' {u}ᶜ)

theorem inherited_fst (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty) (u : U n) :
    (inherited K u).map Prod.fst = old K u := by
  rw [inherited,old,← joint_fst hn hK,Measure.restrict_map measurable_fst
    (measurableSet_singleton _).compl]

omit [NeZero n] in
private theorem plane_normal (u : U n) (t : ℝ)
    (he : (L : Set (E n)) = (K : Set (E n)) ∩ {x | ⟪x,u.val⟫ ≤ t})
    {x : E n} (hx : x ∈ frontier (L : Set (E n))) (ht : ⟪x,u.val⟫ = t) :
    L.IsOuterNormal x u.val := by
  apply isOuterNormal_iff.mpr
  refine ⟨hx,mem_sphere_zero_iff_norm.mp u.property,?_⟩
  rw [he]
  intro y hy
  rw [real_inner_comm y u.val,real_inner_comm x u.val,ht]
  exact hy.2

omit [NeZero n] in
private theorem strict_frontier (u : U n) (t : ℝ)
    (he : (L : Set (E n)) = (K : Set (E n)) ∩ {x | ⟪x,u.val⟫ ≤ t}) :
    {x | ⟪x,u.val⟫ < t} ∩ frontier (L : Set (E n)) ⊆
      {x | ⟪x,u.val⟫ < t} ∩ frontier (K : Set (E n)) := by
  rintro x ⟨ht,hx⟩
  rw [he] at hx
  refine ⟨ht,closure_mono inter_subset_left hx.1,fun hi => hx.2 ?_⟩
  rw [interior_inter]
  exact ⟨hi,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((isOpen_lt (show Continuous (fun y : E n => ⟪y,u.val⟫) by fun_prop)
      (continuous_const (y := t))).mem_nhds ht) (fun _ h => h.le))⟩

private theorem inherited_le (hn : 2 ≤ n)
    (hK : (interior (K : Set (E n))).Nonempty) (hL : (interior (L : Set (E n))).Nonempty)
    (u : U n) (t : ℝ)
    (he : (L : Set (E n)) = (K : Set (E n)) ∩ {x | ⟪x,u.val⟫ ≤ t}) :
    inherited L u ≤ (joint K).restrict (Prod.snd ⁻¹' {x | ⟪x,u.val⟫ < t}) := by
  let O := {x : E n | ⟪x,u.val⟫ < t}
  have ho : MeasurableSet O := (isOpen_lt (show Continuous (fun y : E n => ⟪y,u.val⟫)
    by fun_prop) (continuous_const (y := t))).measurableSet
  have h₁ : (fun x => (normal L x,x)) ⁻¹' (Prod.fst ⁻¹' {u}ᶜ) ≤ᵐ[surf L] O := by
    filter_upwards [ae_unique hn hL,ae_frontier L] with x hx hf
    intro hxu
    have hle := (normal_spec hL hf).mem
    rw [← SetLike.mem_coe,he] at hle
    exact lt_of_le_of_ne hle.2 fun eq => hxu
      (hx.unique (normal_spec hL hf) (plane_normal u t he hf eq))
  have h₂ : (fun x => (normal L x,x)) =ᵐ[(surf L).restrict O] (fun x => (normal K x,x)) := by
    apply (ae_restrict_iff' ho).mpr
    filter_upwards [ae_unique hn hL,ae_frontier L] with x hx hf ht
    have hf' := (strict_frontier u t he ⟨ht,hf⟩).2
    have h := normal_spec hK hf'
    refine Prod.ext (hx.unique (normal_spec hL hf) ?_) rfl
    apply isOuterNormal_iff.mpr
    refine ⟨hf,h.norm_eq_one,?_⟩
    rw [he]
    exact fun _ hy => h.inner_le hy.1
  have h₃ : (surf L).restrict O ≤ (surf K).restrict O := by
    rw [surf,surf,Measure.restrict_restrict ho,Measure.restrict_restrict ho]
    exact Measure.restrict_mono (strict_frontier u t he) le_rfl
  rw [inherited,joint,joint,
    Measure.restrict_map_of_aemeasurable (ae_pair hn hL)
      (measurable_fst (measurableSet_singleton _).compl),
    Measure.restrict_map_of_aemeasurable (ae_pair hn hK) (measurable_snd ho)]
  apply le_trans (Measure.map_mono_of_aemeasurable (Measure.restrict_mono_ae h₁)
    ((ae_pair hn hL).mono_measure Measure.restrict_le_self))
  rw [Measure.map_congr h₂]
  exact Measure.map_mono_of_aemeasurable h₃
    ((ae_pair hn hK).mono_measure Measure.restrict_le_self)

theorem split_joint (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty)
    (u : U n) (p : Ioo (0 : ℝ) 1) :
    let A := capBody hK (-u) ⟨1 - p.val,Ioo.one_sub_mem p.property⟩
    let B := capBody hK u p
    inherited A u + inherited B (-u) = joint K := by
  intro A B
  let t := capHeight hK u p
  have hA : (interior (A : Set (E n))).Nonempty := interior_capBody _ _ _
  have hB : (interior (B : Set (E n))).Nonempty := interior_capBody _ _ _
  have := joint_finite hn hA
  have := joint_finite hn hB
  have : IsFiniteMeasure (inherited A u + inherited B (-u)) := by unfold inherited; infer_instance
  apply Measure.eq_of_le_of_measure_univ_eq
  · have he : (B : Set (E n)) = (K : Set (E n)) ∩ {x | ⟪x,(-u).val⟫ ≤ -t} := by
      ext x
      simp [B,coe_capBody,capSet,show (-u).val = -u.val from rfl,inner_neg_right,t]
    refine le_trans (add_le_add (inherited_le hn hK hA u t (coe_lower_cap hK u p))
      (inherited_le hn hK hB (-u) (-t) he)) ?_
    rw [← Measure.restrict_union]
    · exact Measure.restrict_le_self
    · apply Set.disjoint_left.mpr
      intro z hz hz'
      change ⟪z.2,u.val⟫ < t at hz
      change ⟪z.2,-u.val⟫ < -t at hz'
      rw [inner_neg_right] at hz'
      exact (not_lt.mpr hz.le) (neg_lt_neg_iff.mp hz')
    · exact measurable_snd ((isOpen_lt (show Continuous (fun y : E n => ⟪y,(-u).val⟫)
        by fun_prop) (continuous_const (y := -t))).measurableSet)
  · have hm : (inherited A u + inherited B (-u)).map Prod.fst = (joint K).map Prod.fst := by
      rw [Measure.map_add _ _ measurable_fst,inherited_fst hn hA,inherited_fst hn hB,joint_fst hn hK]
      exact (old_cap hK u p).1
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]
      using congrArg (fun μ => μ univ) hm

end Dar.Boundary
