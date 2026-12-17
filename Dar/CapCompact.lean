module

public import Dar.CapFrame
public import Dar.EuclideanPair

@[expose] public section

/-!
# A normalized limit of cap pairs

After a change of coordinates the two caps lie in a fixed compact set.
Continuity of the intersection volume preserves maximality in the limit.
The limiting overlap has volume one, and after a common translation it
contains the origin in its interior.
-/

open MeasureTheory Set Filter Topology ConvexBody TopologicalSpace
open scoped Pointwise RealInnerProductSpace symmDiff

namespace Dar.Cut
open Competitor WidthFrame

variable {n : ℕ} {K L C X Y : ConvexBody (E n)} {P : Bodies n} {w : ℝ}
variable {μ ν : Measure (U n)} {u : ℕ → U n} {p : ℕ → Ioo (0 : ℝ) 1}
variable {pos : Position P K L C}

private theorem symmDiff_zero {F : ℕ → ConvexBody (E n)} (hf : Tendsto F atTop (𝓝 X)) :
    Tendsto (fun i => volume.real ((F i : Set (E n)) ∆ (X : Set (E n)))) atTop (𝓝 0) := by
  have hc : Continuous (ConvexBody.map (coord n).toContinuousLinearMap) := by
    apply ConvexBody.isometry_toNonemptyCompacts.isEmbedding.continuous_iff.mpr
    refine ((coord n).continuous.nonemptyCompacts_map.comp
      ConvexBody.isometry_toNonemptyCompacts.continuous).congr ?_
    intro B
    apply NonemptyCompacts.ext
    simp only [Function.comp_apply,coe_toNonemptyCompacts,coe_map,NonemptyCompacts.coe_map]
    rfl
  refine (Bodies.tendsto_volume_symmDiff ((hc.tendsto _).comp hf)).congr ?_
  intro i
  rw [← coord_volume ((F i : Set (E n)) ∆ (X : Set (E n))),image_symmDiff (coord n).injective,
    Function.comp_apply,coe_map,coe_map]
  rfl

/-- Continuity of intersection volume, also at degenerate intersections. -/
theorem tendsto_inter_volume {F G : ℕ → ConvexBody (E n)}
    (hf : Tendsto F atTop (𝓝 X)) (hg : Tendsto G atTop (𝓝 Y)) :
    Tendsto (fun i => volume.real ((F i : Set (E n)) ∩ (G i : Set (E n)))) atTop
      (𝓝 (volume.real ((X : Set (E n)) ∩ (Y : Set (E n))))) := by
  have h := (symmDiff_zero hf).add (symmDiff_zero hg)
  rw [zero_add] at h
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
  have hs : ((F i : Set (E n)) ∩ (G i : Set (E n))) ∆ ((X : Set (E n)) ∩ (Y : Set (E n))) ⊆
      ((F i : Set (E n)) ∆ (X : Set (E n))) ∪ ((G i : Set (E n)) ∆ (Y : Set (E n))) := by
    intro x
    simp only [Set.symmDiff_def,mem_union,Set.mem_sdiff,mem_inter_iff]
    tauto
  have ha := (F i).isCompact.inter (G i).isCompact
  have hb := X.isCompact.inter Y.isCompact
  rw [Real.dist_eq]
  refine (abs_measureReal_sub_le_measureReal_symmDiff' ha.measurableSet.nullMeasurableSet
    hb.measurableSet.nullMeasurableSet ha.measure_lt_top.ne hb.measure_lt_top.ne).trans ?_
  exact (measureReal_mono hs (measure_union_ne_top
    (measure_symmDiff_ne_top (F i).isCompact.measure_lt_top.ne X.isCompact.measure_lt_top.ne)
    (measure_symmDiff_ne_top (G i).isCompact.measure_lt_top.ne Y.isCompact.measure_lt_top.ne))).trans
    (measureReal_union_le _ _)

/-- An interior point of the limit is the center of a ball contained in
every sufficiently late member of the sequence. -/
theorem eventual_inball {F : ℕ → ConvexBody (E n)} (hf : Tendsto F atTop (𝓝 X))
    (hx : (0 : E n) ∈ interior (X : Set (E n))) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, Metric.ball (0 : E n) r ⊆ (F i : Set (E n)) := by
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [hf.eventually (Metric.ball_mem_nhds _ (half_pos hr))] with i hi
  have hdist : dist (F i) X < r/2 := hi
  intro x hx'
  have ha : ConvexBody.singleton x ≤ F i := by
    apply le_iff_forall_innerSupportFun_sphere_le.mpr
    intro v
    have hv := mem_sphere_zero_iff_norm.mp v.property
    have hlow : r ≤ X.innerSupportFun v.val := by
      have hm : r • v.val ∈ X := hball (by
        rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le,hv,mul_one])
      have hh := X.inner_le_innerSupportFun v.val hm
      rwa [real_inner_smul_left,real_inner_self_eq_norm_sq,hv,one_pow,mul_one] at hh
    have hh := (abs_le.mp (abs_innerSupportFun_sphere_sub_le_dist (F i) X v)).1
    apply innerSupportFun_le_iff.mpr
    intro y hy
    rw [← SetLike.mem_coe,coe_singleton,mem_singleton_iff] at hy
    subst y
    refine (real_inner_le_norm x v.val).trans ?_
    rw [hv,mul_one]
    rw [Metric.mem_ball,dist_zero_right] at hx'
    linarith only [hx',hh,hlow,hdist]
  exact ha (show x ∈ ConvexBody.singleton x by rw [← SetLike.mem_coe,coe_singleton]; simp)

theorem frame_sum_volume {v : U n} {q : Ioo (0 : ℝ) 1} (A : CutPiece pos v q) {e : E n ≃L[ℝ] E n} (a : E n)
    (he : ∀ S : Set (E n), volume.real (e '' S) = volume.real S / q.val) :
    volume.real (↑(frame e a A.X + frame e a (A.z +ᵥ A.Y)) : Set (E n)) =
      A.Q.volumes.sumVol / q.val := by
  have hh : A.X + (A.z +ᵥ A.Y) = A.z +ᵥ (A.X + A.Y) := by
    simpa only [zero_vadd,zero_add] using Selection.sum_translate 0 A.z A.X A.Y
  rw [frame_sum,frame_volume _ _ he,hh,A.sum,coe_vadd,Measure.real,measure_vadd]
  rfl

private theorem limit_inter (A : ∀ i, CutPiece pos (u i) (p i))
    (hlim : CapLimits μ ν A atTop) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {e : ℕ → E n ≃L[ℝ] E n} {a : ℕ → E n}
    (he : ∀ i (S : Set (E n)), volume.real (e i '' S) = volume.real S / (p (φ i)).val)
    (hx : Tendsto (fun i => frame (e i) (a i) (A (φ i)).X) atTop (𝓝 X))
    (hy : Tendsto (fun i => frame (e i) (a i) ((A (φ i)).z +ᵥ (A (φ i)).Y)) atTop (𝓝 Y)) :
    volume.real ((X : Set (E n)) ∩ (Y : Set (E n))) = 1 ∧
      ∀ z : E n, volume.real ((X : Set (E n)) ∩ (z +ᵥ (Y : Set (E n)))) ≤ 1 := by
  have ho := hlim.overlap.comp hφ.tendsto_atTop
  constructor
  · apply tendsto_nhds_unique (tendsto_inter_volume hx hy)
    refine ho.congr fun i => ?_
    rw [← frame_inter,frame_volume _ _ (he i),(A (φ i)).volume]
    rfl
  intro z
  rw [← coe_vadd]
  refine le_of_tendsto_of_tendsto' (tendsto_inter_volume hx (translate_tendsto hy z))
    ho (fun i => ?_)
  rw [coe_vadd]
  exact frame_maximum _ _ _ (he i)

private theorem limit_minimizer (hp : (model.data w).Minimizer w n P)
    (A : ∀ i, CutPiece pos (u i) (p i)) (hlim : CapLimits μ ν A atTop)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {e : ℕ → E n ≃L[ℝ] E n} {a : ℕ → E n}
    (he : ∀ i (S : Set (E n)), volume.real (e i '' S) = volume.real S / (p (φ i)).val)
    (hx : Tendsto (fun i => frame (e i) (a i) (A (φ i)).X) atTop (𝓝 X))
    (hy : Tendsto (fun i => frame (e i) (a i) ((A (φ i)).z +ᵥ (A (φ i)).Y)) atTop (𝓝 Y))
    (hz : (0 : E n) ∈ interior ((X : Set (E n)) ∩ (Y : Set (E n)))) :
    ∃ (Q : Bodies n) (Z : ConvexBody (E n)), (model.data w).Minimizer w n Q ∧
      Position Q X Y Z := by
  let Z : ConvexBody (E n) := ⟨(X : Set (E n)) ∩ (Y : Set (E n)),X.convex.inter Y.convex,
    X.isCompact.inter Y.isCompact,⟨0,interior_subset hz⟩⟩
  obtain ⟨hu,hm⟩ := limit_inter A hlim hφ he hx hy
  obtain ⟨Q,hq,hi,hm'⟩ := euclidean_pair (C := Z) rfl hz hu hm
  have hX : volume.real Q.K = volume.real P.K := by
    rw [← hq.left]
    apply tendsto_nhds_unique ((Convex.continuous_volumeReal_convexBody.tendsto X).comp hx)
    refine tendsto_const_nhds.congr fun i => ?_
    simp only [Function.comp_apply]
    rw [frame_volume _ _ (he i),(A (φ i)).volX,mul_div_cancel_left₀ _ (p (φ i)).property.1.ne']
  have hY : volume.real Q.L = volume.real P.L := by
    rw [← hq.right]
    apply tendsto_nhds_unique ((Convex.continuous_volumeReal_convexBody.tendsto Y).comp hy)
    refine tendsto_const_nhds.congr fun i => ?_
    simp only [Function.comp_apply]
    symm
    rw [frame_volume _ _ (he i),coe_vadd,Measure.real,measure_vadd,← Measure.real,(A (φ i)).volY,
      mul_div_cancel_left₀ _ (p (φ i)).property.1.ne']
  have hsum : Q.volumes.sumVol = P.volumes.sumVol := by
    rw [← hq.sum]
    apply tendsto_nhds_unique ((Convex.continuous_volumeReal_convexBody.tendsto (X+Y)).comp
      (hx.add hy))
    exact (hlim.sum.comp hφ.tendsto_atTop).congr fun i =>
      (frame_sum_volume (A (φ i)) (a i) (he i)).symm
  have hprod : Q.volumes.prodVol = P.volumes.prodVol := congrArg₂ (· * ·) hX hY
  have hmax : Q.volumes.maxVol = P.volumes.maxVol := hm'.trans hp.normalized.symm
  refine ⟨Q,Z,⟨hi,hm',?_⟩,hq⟩
  rw [hp.attained]
  change P.volumes.quotient w n = Q.volumes.quotient w n
  rw [DarVolumes.quotient,DarVolumes.quotient,hsum,hprod,hmax]

/-- Compactness for nearly balanced pairs of caps. The frames have
absolute Jacobian equal to the reciprocal of the cap fraction. Both
summands use the same translation after the overlap is maximized. -/
theorem normalized_caps (hn : 2 ≤ n) (hp : (model.data w).Minimizer w n P)
    (A : ∀ i, CutPiece pos (u i) (p i)) (hlim : CapLimits μ ν A atTop) :
    ∃ (φ : ℕ → ℕ) (e : ℕ → E n ≃L[ℝ] E n) (a : ℕ → E n)
      (Q : Bodies n) (X Y Z : ConvexBody (E n)),
      StrictMono φ ∧
      (∀ i (S : Set (E n)), volume.real (e i '' S) = volume.real S / (p (φ i)).val) ∧
      (model.data w).Minimizer w n Q ∧ Position Q X Y Z ∧
      Tendsto (fun i => frame (e i) (a i) (A (φ i)).X) atTop (𝓝 X) ∧
      Tendsto (fun i => frame (e i) (a i) ((A (φ i)).z +ᵥ (A (φ i)).Y)) atTop (𝓝 Y) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, Metric.ball (0 : E n) r ⊆
        (frame (e i) (a i) (A (φ i)).Z : Set (E n)) := by
  obtain ⟨b,hb⟩ := hlim.sum.bddAbove_range
  obtain ⟨D,hD,hr⟩ := cap_frames (pos := pos) (by omega) b
  choose e a he hx hy using fun i => hr (A i) (hb (mem_range_self i))
  let F (i : ℕ) := frame (e i) (a i) (A i).X
  let G (i : ℕ) := frame (e i) (a i) ((A i).z +ᵥ (A i).Y)
  have hc := ConvexBody.isCompact_setOf_subset hD
  obtain ⟨⟨X,Y⟩,_,φ,hφ,ht⟩ := (hc.prod hc).tendsto_subseq
    (x := fun i => (F i,G i)) (fun i => ⟨hx i,hy i⟩)
  rw [nhds_prod_eq] at ht
  have hX : Tendsto (F ∘ φ) atTop (𝓝 X) := ht.fst
  have hY : Tendsto (G ∘ φ) atTop (𝓝 Y) := ht.snd
  have hu := (limit_inter A hlim hφ (e := e ∘ φ) (a := a ∘ φ) (fun i => he (φ i)) hX hY).1
  have hi : (interior ((X : Set (E n)) ∩ (Y : Set (E n)))).Nonempty := by
    refine nonempty_iff_ne_empty.mpr fun hm => ?_
    have hz : volume ((X : Set (E n)) ∩ (Y : Set (E n))) = 0 :=
      (X.convex.inter Y.convex).addHaar_eq_zero_iff_interior_eq_empty.mpr hm
    simp [Measure.real,hz] at hu
  obtain ⟨x,hx0⟩ := hi
  have hz : (0 : E n) ∈ interior ((↑(-x +ᵥ X) : Set (E n)) ∩ (↑(-x +ᵥ Y) : Set (E n))) := by
    rw [coe_vadd,coe_vadd,← vadd_set_inter,interior_vadd]
    exact mem_vadd_set.mpr ⟨x,hx0,neg_add_cancel _⟩
  let c (i : ℕ) := -x + a (φ i)
  have hF : Tendsto (fun i => frame (e (φ i)) (c i) (A (φ i)).X) atTop (𝓝 (-x +ᵥ X)) := by
    refine (translate_tendsto hX (-x)).congr fun i => ?_
    simp only [Function.comp_apply,F,frame,c,add_vadd]
  have hG : Tendsto (fun i => frame (e (φ i)) (c i) ((A (φ i)).z +ᵥ (A (φ i)).Y))
      atTop (𝓝 (-x +ᵥ Y)) := by
    refine (translate_tendsto hY (-x)).congr fun i => ?_
    simp only [Function.comp_apply,G,frame,c,add_vadd]
  obtain ⟨Q,Z,hq,hpos⟩ := limit_minimizer hp A hlim hφ (e := e ∘ φ) (a := c)
    (fun i => he (φ i)) hF hG hz
  refine ⟨φ,e ∘ φ,c,Q,-x +ᵥ X,-x +ᵥ Y,Z,hφ,fun i => he (φ i),hq,hpos,hF,hG,?_⟩
  rw [interior_inter] at hz
  obtain ⟨r,hr,hr'⟩ := eventual_inball hF hz.1
  obtain ⟨s,hs,hs'⟩ := eventual_inball hG hz.2
  refine ⟨min r s,lt_min hr hs,?_⟩
  filter_upwards [hr',hs'] with i h₁ h₂
  rw [frame_inter]
  exact subset_inter ((Metric.ball_subset_ball (min_le_left _ _)).trans h₁)
    ((Metric.ball_subset_ball (min_le_right _ _)).trans h₂)

end Dar.Cut
