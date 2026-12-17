module

public import Dar.Attainment
public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.MixedVolume.Basic
public import TauCeti.Analysis.Convex.Measure

@[expose] public section

/-!
# Compactness for the minimum problem

Translated intersections satisfy the same symmetric-difference estimate
at every translation. Hausdorff continuity of volume, applied also to
the convex hull of the union, gives convergence in symmetric difference.
These two facts allow passage to the limit in the quotient and in the
normalization after Blaschke selection.
-/

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped Pointwise ENNReal symmDiff

namespace Dar.Bodies

variable {n : ℕ}

/-- Uniform estimate for the overlap at any fixed translation. -/
theorem overlap_abs_sub_le (P Q : Bodies n) (z : Space n) :
    |volume.real (P.K ∩ shift z P.L) - volume.real (Q.K ∩ shift z Q.L)| ≤
      volume.real (P.K ∆ Q.K) + volume.real (P.L ∆ Q.L) := by
  have c (T : Bodies n) : IsCompact (shift z T.L) :=
    T.compactL.image (continuous_const.add continuous_id)
  have ci (T : Bodies n) : IsCompact (T.K ∩ shift z T.L) :=
    T.compactK.inter (c T)
  have hs : (P.K ∩ shift z P.L) ∆ (Q.K ∩ shift z Q.L) ⊆
      (P.K ∆ Q.K) ∪ (shift z P.L ∆ shift z Q.L) := by
    intro x
    simp only [Set.symmDiff_def, mem_union, Set.mem_sdiff, mem_inter_iff]
    tauto
  have hv : volume.real (shift z P.L ∆ shift z Q.L) = volume.real (P.L ∆ Q.L) := by
    rw [Measure.real, shift, shift, image_add_left, image_add_left, ← preimage_symmDiff,
      measure_preimage_add]
    rfl
  refine (abs_measureReal_sub_le_measureReal_symmDiff'
    (ci P).measurableSet.nullMeasurableSet (ci Q).measurableSet.nullMeasurableSet
    (ci P).measure_lt_top.ne (ci Q).measure_lt_top.ne).trans ?_
  refine (measureReal_mono hs (measure_union_ne_top
    (measure_symmDiff_ne_top P.compactK.measure_lt_top.ne Q.compactK.measure_lt_top.ne)
    (measure_symmDiff_ne_top (c P).measure_lt_top.ne (c Q).measure_lt_top.ne))).trans ?_
  exact (measureReal_union_le _ _).trans_eq (congrArg (_ + ·) hv)

private theorem max_sub_le (P Q : Bodies n) :
    P.M - Q.M ≤ volume.real (P.K ∆ Q.K) + volume.real (P.L ∆ Q.L) := by
  obtain ⟨z, hz⟩ := P.maximum.1
  have hq : volume.real (Q.K ∩ shift z Q.L) ≤ Q.M := Q.maximum.2 ⟨z, rfl⟩
  rw [← hz]
  exact (sub_le_sub_left hq _).trans ((le_abs_self _).trans (P.overlap_abs_sub_le Q z))

/-- The estimate for the maximum overlap in Lemma 3.1. -/
theorem max_abs_sub_le (P Q : Bodies n) :
    |P.M - Q.M| ≤ volume.real (P.K ∆ Q.K) + volume.real (P.L ∆ Q.L) := by
  rw [abs_sub_le_iff]
  refine ⟨P.max_sub_le Q, ?_⟩
  simpa only [symmDiff_comm Q.K, symmDiff_comm Q.L] using Q.max_sub_le P

/-- Hausdorff continuity of volume in the product coordinates of `Dar.Space`. -/
theorem continuous_volume :
    Continuous fun K : ConvexBody (Space n) => volume.real (K : Set (Space n)) := by
  let f := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have hc : Continuous (ConvexBody.map f.toContinuousLinearMap) := by
    apply ConvexBody.isometry_toNonemptyCompacts.isEmbedding.continuous_iff.mpr
    refine (f.continuous.nonemptyCompacts_map.comp
      ConvexBody.isometry_toNonemptyCompacts.continuous).congr ?_
    intro K
    apply NonemptyCompacts.ext
    simp only [Function.comp_apply, ConvexBody.coe_toNonemptyCompacts, ConvexBody.coe_map,
      NonemptyCompacts.coe_map]
    rfl
  refine (Convex.continuous_volumeReal_convexBody.comp hc).congr ?_
  intro K
  have hp : MeasurePreserving f volume volume := PiLp.volume_preserving_toLp (Fin n)
  have hm := hp.measure_preimage_emb f.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (f '' (K : Set (Space n)))
  rw [Set.preimage_image_eq _ f.injective] at hm
  simp only [Function.comp_apply, ConvexBody.coe_map]
  exact congrArg ENNReal.toReal hm.symm

private noncomputable def joinHull (K L : ConvexBody (Space n)) : ConvexBody (Space n) :=
  (K.toNonemptyCompacts ⊔ L.toNonemptyCompacts).convexHullBody

private theorem symmDiff_le_hull (K L : ConvexBody (Space n)) :
    volume.real ((K : Set (Space n)) ∆ (L : Set (Space n))) ≤
      2 * volume.real (joinHull K L : Set (Space n)) -
        volume.real (K : Set (Space n)) - volume.real (L : Set (Space n)) := by
  have hs : (K : Set (Space n)) ∪ (L : Set (Space n)) ⊆ (joinHull K L : Set (Space n)) :=
    subset_convexHull ℝ _
  have hu := measureReal_mono (μ := volume) hs (joinHull K L).isCompact.measure_lt_top.ne
  have hk := K.isCompact.measure_lt_top (μ := volume)
  have hl := L.isCompact.measure_lt_top (μ := volume)
  have hu' := measureReal_union_add_inter L.isCompact.measurableSet hk.ne hl.ne
  have h₁ := measureReal_sdiff_add_inter L.isCompact.measurableSet hk.ne
  have h₂ := measureReal_sdiff_add_inter K.isCompact.measurableSet hl.ne
  rw [inter_comm] at h₂
  rw [measureReal_symmDiff_eq K.isCompact.measurableSet L.isCompact.measurableSet hk.ne hl.ne]
  linarith only [hu, hu', h₁, h₂]

/-- Hausdorff convergence implies convergence in symmetric difference,
including at limits of lower dimension. -/
theorem tendsto_volume_symmDiff {ι : Type*} {l : Filter ι}
    {A : ι → ConvexBody (Space n)} {K : ConvexBody (Space n)} (h : Tendsto A l (𝓝 K)) :
    Tendsto (fun i => volume.real ((A i : Set (Space n)) ∆ (K : Set (Space n)))) l (𝓝 0) := by
  have hc : Continuous fun L : ConvexBody (Space n) => joinHull L K :=
    NonemptyCompacts.lipschitzWith_one_convexHullBody.continuous.comp
      (ConvexBody.isometry_toNonemptyCompacts.continuous.sup continuous_const)
  have hj : Tendsto (fun i => joinHull (A i) K) l (𝓝 K) := by
    have hj' := (hc.tendsto K).comp h
    simpa only [Function.comp_def, joinHull, sup_idem, ConvexBody.toNonemptyCompacts_convexHullBody]
      using hj'
  have hm := (((continuous_volume.tendsto K).comp hj).const_mul 2).sub
    ((continuous_volume.tendsto K).comp h)
  have hb := hm.sub_const (volume.real (K : Set (Space n)))
  rw [show 2 * volume.real (K : Set (Space n)) - volume.real (K : Set (Space n)) -
    volume.real (K : Set (Space n)) = 0 by ring] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => measureReal_nonneg) (fun i => symmDiff_le_hull (A i) K)


/-- The two bodies viewed in the Hausdorff metric space. -/
def firstBody (P : Bodies n) : ConvexBody (Space n) :=
  ⟨P.K, P.convexK, P.compactK, P.intK.mono interior_subset⟩

def secondBody (P : Bodies n) : ConvexBody (Space n) :=
  ⟨P.L, P.convexL, P.compactL, P.intL.mono interior_subset⟩

section Convergence

variable {ι : Type*} {l : Filter ι} {A : ι → Bodies n} {P : Bodies n}

private theorem tendsto_of_overlap_bound
    (hk : Tendsto (fun i => (A i).firstBody) l (𝓝 P.firstBody))
    (hl : Tendsto (fun i => (A i).secondBody) l (𝓝 P.secondBody))
    (f : Bodies n → ℝ) (hf : ∀ Q : Bodies n, |f Q - f P| ≤
      volume.real (Q.K ∆ P.K) + volume.real (Q.L ∆ P.L)) :
    Tendsto (fun i => f (A i)) l (𝓝 (f P)) := by
  have h := (tendsto_volume_symmDiff hk).add (tendsto_volume_symmDiff hl)
  rw [zero_add] at h
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => dist_nonneg) ?_
  intro i
  simp only [Real.dist_eq]
  exact hf (A i)

/-- Continuity of the maximum overlap in the Hausdorff topology. -/
theorem tendsto_max_overlap
    (hk : Tendsto (fun i => (A i).firstBody) l (𝓝 P.firstBody))
    (hl : Tendsto (fun i => (A i).secondBody) l (𝓝 P.secondBody)) :
    Tendsto (fun i => (A i).M) l (𝓝 P.M) :=
  tendsto_of_overlap_bound hk hl M (fun Q => Q.max_abs_sub_le P)

/-- Continuity at a fixed displacement, including the origin. -/
theorem tendsto_overlap
    (hk : Tendsto (fun i => (A i).firstBody) l (𝓝 P.firstBody))
    (hl : Tendsto (fun i => (A i).secondBody) l (𝓝 P.secondBody)) (z : Space n) :
    Tendsto (fun i => volume.real ((A i).K ∩ shift z (A i).L)) l
      (𝓝 (volume.real (P.K ∩ shift z P.L))) :=
  tendsto_of_overlap_bound hk hl (fun Q => volume.real (Q.K ∩ shift z Q.L))
    (fun Q => Q.overlap_abs_sub_le P z)

/-- No restriction on the weight is needed for continuity at a genuine pair. -/
theorem tendsto_quotient
    (hk : Tendsto (fun i => (A i).firstBody) l (𝓝 P.firstBody))
    (hl : Tendsto (fun i => (A i).secondBody) l (𝓝 P.secondBody)) (w : ℝ) :
    Tendsto (fun i => (A i).volumes.quotient w n) l (𝓝 (P.volumes.quotient w n)) := by
  have hp : Tendsto (fun i => (A i).volumes.prodVol) l (𝓝 P.volumes.prodVol) :=
    ((continuous_volume.tendsto _).comp hk).mul ((continuous_volume.tendsto _).comp hl)
  have hs : Tendsto (fun i => (A i).volumes.sumVol) l (𝓝 P.volumes.sumVol) := by
    have hs := (continuous_volume.tendsto _).comp (hk.add hl)
    simp only [Function.comp_def, ConvexBody.coe_add] at hs
    exact hs
  exact ((hs.const_mul _).mul
    ((tendsto_max_overlap hk hl).rpow_const (Or.inl P.posM.ne'))).div
    (hp.rpow_const (Or.inl P.volumes.prod_pos.ne'))
    (Real.rpow_pos_of_pos P.volumes.prod_pos _).ne'

end Convergence

private theorem nonempty_interior_of_lower {B : ℕ → ConvexBody (Space n)}
    {K : ConvexBody (Space n)} (hk : Tendsto B atTop (𝓝 K))
    {ε : ℝ} (he : 0 < ε) (h : ∀ᶠ i in atTop, ε ≤ volume.real (B i : Set (Space n))) :
    (interior (K : Set (Space n))).Nonempty := by
  have hv := he.trans_le (ge_of_tendsto ((continuous_volume.tendsto _).comp hk) h)
  apply Set.nonempty_iff_ne_empty.mpr
  intro hempty
  have hz : volume (K : Set (Space n)) = 0 :=
    K.convex.addHaar_eq_zero_iff_interior_eq_empty.mpr hempty
  exact hv.ne' (by simp [Measure.real, hz])

/-- The limit of a bounded minimizing sequence in maximum position still
has maximum position. A uniform positive lower bound on the overlap
excludes loss of dimension. -/
theorem attained_of_bounded_sequence {w d ε R : ℝ} (A : ℕ → Bodies n)
    (hr : 0 ≤ R) (hb : ∀ i x, x ∈ (A i).K ∪ (A i).L → ‖x‖ ≤ R)
    (he : 0 < ε) (hm : ∀ᶠ i in atTop, ε ≤ (A i).M)
    (hp : ∀ i, volume.real ((A i).K ∩ (A i).L) = (A i).M)
    (hd : Tendsto (fun i => (A i).volumes.quotient w n) atTop (𝓝 d)) :
    ∃ P : Bodies n, volume.real (P.K ∩ P.L) = P.M ∧ P.volumes.quotient w n = d := by
  obtain ⟨K, φ, hφ, hk⟩ := ConvexBody.blaschke_selection
    (K := fun i => (A i).firstBody) hr (fun i x hx => hb i x (.inl hx))
  obtain ⟨L, ψ, hψ, hl⟩ := ConvexBody.blaschke_selection
    (K := fun i => (A (φ i)).secondBody) hr (fun i x hx => hb (φ i) x (.inr hx))
  let σ := φ ∘ ψ
  have hσ : Tendsto σ atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hk' : Tendsto (fun i => (A (σ i)).firstBody) atTop (𝓝 K) := hk.comp hψ.tendsto_atTop
  have hl' : Tendsto (fun i => (A (σ i)).secondBody) atTop (𝓝 L) := hl
  have ik := nonempty_interior_of_lower hk' he
    ((hσ.eventually hm).mono fun i hi => hi.trans (A (σ i)).max_le.1)
  have il := nonempty_interior_of_lower hl' he
    ((hσ.eventually hm).mono fun i hi => hi.trans (A (σ i)).max_le.2)
  let P := ofSets (K : Set (Space n)) (L : Set (Space n))
    K.isCompact L.isCompact K.convex L.convex ik il
  have hK : Tendsto (fun i => ((A ∘ σ) i).firstBody) atTop (𝓝 P.firstBody) := hk'
  have hL : Tendsto (fun i => ((A ∘ σ) i).secondBody) atTop (𝓝 P.secondBody) := hl'
  refine ⟨P, ?_, tendsto_nhds_unique (tendsto_quotient hK hL w) (hd.comp hσ)⟩
  have hz (S : Set (Space n)) : shift 0 S = S := by simp [shift]
  have hi := tendsto_overlap hK hL 0
  simp only [hz] at hi
  exact tendsto_nhds_unique hi ((tendsto_max_overlap hK hL).congr'
    (Eventually.of_forall fun i => (hp (σ i)).symm))

end Dar.Bodies
