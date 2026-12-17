module

public import Dar.WidthFrame
public import Dar.EuclideanPair
import PaperLib.Geometry.Convex.Homothetic

@[expose] public section

/-!
# Compactness of the width selection problem

Normalize a sequence of minimizing pairs in volume-preserving frames.
The overlaps have volume one throughout. Their Hausdorff limit is the
whole intersection of the limiting pair, even when the initial choices
of origin approach the boundary. One final common translation puts the
origin in the interior of this limit.
-/

open MeasureTheory Set Metric Filter Topology ConvexBody TopologicalSpace
open scoped Pointwise RealInnerProductSpace

namespace Dar
open Competitor

variable {n r : ℕ} {K L C : ConvexBody (E n)} {G : Geometry} {w b : ℝ}

namespace WidthFrame

variable {A B F : ℕ → ConvexBody (E n)}

private theorem vol_limit (ha : Tendsto A atTop (𝓝 K)) :
    Tendsto (fun i => volume.real (A i : Set (E n))) atTop (𝓝 (volume.real (K : Set (E n)))) :=
  (Convex.continuous_volumeReal_convexBody.tendsto _).comp ha

private theorem subset_limit (ha : Tendsto A atTop (𝓝 K)) (hb : Tendsto B atTop (𝓝 L))
    (hs : ∀ i, A i ≤ B i) : K ≤ L := by
  apply le_iff_forall_innerSupportFun_sphere_le.mpr
  intro u
  have hc : Continuous (fun X : ConvexBody (E n) => X.innerSupportFun u.val) :=
    LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun X Y => by
      rw [Real.dist_eq, NNReal.coe_one, one_mul]
      exact abs_innerSupportFun_sphere_sub_le_dist X Y u)
  exact le_of_tendsto_of_tendsto ((hc.tendsto _).comp ha) ((hc.tendsto _).comp hb)
    (Eventually.of_forall fun i => le_iff_forall_innerSupportFun_sphere_le.mp (hs i) u)

private noncomputable def hull (X Y : ConvexBody (E n)) :=
  (X.toNonemptyCompacts ⊔ Y.toNonemptyCompacts).convexHullBody

private theorem hull_limit (ha : Tendsto A atTop (𝓝 K)) :
    Tendsto (fun i => hull (A i) K) atTop (𝓝 K) := by
  have hc : Continuous (fun X : ConvexBody (E n) => hull X K) :=
    NonemptyCompacts.lipschitzWith_one_convexHullBody.continuous.comp
      (ConvexBody.isometry_toNonemptyCompacts.continuous.sup continuous_const)
  have hj := (hc.tendsto K).comp ha
  simpa only [Function.comp_def, hull, sup_idem, toNonemptyCompacts_convexHullBody] using hj

private theorem hull_bound (X Y : ConvexBody (E n))
    (hv : volume.real ((X : Set (E n)) ∩ Y) ≤ 1) :
    volume.real ((K : Set (E n)) ∩ L) ≤
      volume.real (hull X K : Set (E n)) + volume.real (hull Y L : Set (E n)) -
      (volume.real (X : Set (E n)) + volume.real (Y : Set (E n))) + 1 := by
  have hx : (X : Set (E n)) ∪ K ⊆ ↑(hull X K) := subset_convexHull ℝ _
  have hy : (Y : Set (E n)) ∪ L ⊆ ↑(hull Y L) := subset_convexHull ℝ _
  have hu := measureReal_mono (μ := volume) (Set.union_subset_union
    (subset_union_left.trans hx) (subset_union_left.trans hy))
    ((hull X K).isCompact.union (hull Y L).isCompact).measure_lt_top.ne
  have hi := measureReal_mono (μ := volume) (Set.inter_subset_inter
    (subset_union_right.trans hx) (subset_union_right.trans hy))
    ((hull X K).isCompact.inter (hull Y L).isCompact).measure_lt_top.ne
  have hvol (U V : ConvexBody (E n)) := measureReal_union_add_inter (μ := volume)
    V.isCompact.measurableSet U.isCompact.measure_lt_top.ne V.isCompact.measure_lt_top.ne
  linarith only [hu, hi, hvol X Y, hvol (hull X K) (hull Y L), hv]

/-- The overlap at a fixed translation cannot increase in the limit.
The convex hulls control both errors without assuming interior points. -/
private theorem intersection_bound (ha : Tendsto A atTop (𝓝 K)) (hb : Tendsto B atTop (𝓝 L))
    (hv : ∀ i, volume.real ((A i : Set (E n)) ∩ B i) ≤ 1) :
    volume.real ((K : Set (E n)) ∩ L) ≤ 1 := by
  have hs := (((vol_limit (hull_limit ha)).add (vol_limit (hull_limit hb))).sub
    ((vol_limit ha).add (vol_limit hb))).add_const 1
  rw [sub_self, zero_add] at hs
  exact ge_of_tendsto hs (Eventually.of_forall fun i => hull_bound _ _ (hv i))

private theorem unit_limit (ha : Tendsto A atTop (𝓝 C))
    (hu : ∀ i, volume.real (A i : Set (E n)) = 1) : volume.real (C : Set (E n)) = 1 :=
  tendsto_nhds_unique (vol_limit ha) (tendsto_const_nhds.congr fun i => (hu i).symm)

private theorem full_dim (h : volume.real (C : Set (E n)) = 1) :
    (interior (C : Set (E n))).Nonempty := by
  refine nonempty_iff_ne_empty.mpr fun he => ?_
  have hz : volume (C : Set (E n)) = 0 :=
    C.convex.addHaar_eq_zero_iff_interior_eq_empty.mpr he
  simp [Measure.real, hz] at h

private theorem limit_pair (ha : Tendsto A atTop (𝓝 K)) (hb : Tendsto B atTop (𝓝 L))
    (hf : Tendsto F atTop (𝓝 C)) (h0 : (0 : E n) ∈ interior (C : Set (E n)))
    (hi : ∀ i, (F i : Set (E n)) = (A i : Set (E n)) ∩ B i)
    (hu : ∀ i, volume.real (F i : Set (E n)) = 1)
    (hm : ∀ i (z : E n), volume.real ((A i : Set (E n)) ∩ (z +ᵥ (B i : Set (E n)))) ≤ 1) :
    ∃ Q : Bodies n, Position Q K L C ∧ volume.real (Q.K ∩ Q.L) = Q.M ∧ Q.M = 1 := by
  have hc := unit_limit hf hu
  have hmax (z : E n) : volume.real ((K : Set (E n)) ∩ (z +ᵥ (L : Set (E n)))) ≤ 1 := by
    have hh := intersection_bound ha (translate_tendsto hb z) (fun i => by
      rw [coe_vadd]; exact hm i z)
    rwa [coe_vadd] at hh
  apply euclidean_pair _ h0 hc hmax
  have hK := subset_limit hf ha fun i => (hi i).subset.trans inter_subset_left
  have hL := subset_limit hf hb fun i => (hi i).subset.trans inter_subset_right
  apply PaperLib.Convex.eq_of_subset_of_volume_real_le C.isCompact.isClosed
    (K.convex.inter L.convex) ⟨0,h0⟩ (subset_inter hK hL) (K.isCompact.inter L.isCompact).isBounded
  rw [hc]
  simpa using hmax 0


private theorem image_vol {e : E n ≃L[ℝ] E n}
    (he : ∀ S : Set (E n), volume.real (e '' S) = volume.real S)
    (a : E n) (X : ConvexBody (E n)) :
    volume.real (↑(a +ᵥ X.map e.toContinuousLinearMap) : Set (E n)) =
      volume.real (X : Set (E n)) := by
  rw [coe_vadd, coe_map, Measure.real, measure_vadd]
  exact he _

private theorem image_sum_vol {e : E n ≃L[ℝ] E n}
    (he : ∀ S : Set (E n), volume.real (e '' S) = volume.real S)
    (a : E n) (X Y : ConvexBody (E n)) :
    volume.real (↑((a +ᵥ X.map e.toContinuousLinearMap) + (a +ᵥ Y.map e.toContinuousLinearMap)) :
      Set (E n)) = volume.real (↑(X+Y) : Set (E n)) := by
  rw [← image_vol he (a+a) (X+Y)]
  congr 1
  rw [coe_add, coe_vadd, coe_vadd, coe_vadd, coe_map, coe_map, coe_map, coe_add, Set.image_add]
  ext p
  constructor
  · rintro ⟨_, ⟨u,hu,rfl⟩, _, ⟨v,hv,rfl⟩, rfl⟩
    exact ⟨u+v, add_mem_add hu hv, add_add_add_comm a a u v⟩
  · rintro ⟨_, ⟨u,hu,v,hv,rfl⟩, rfl⟩
    exact ⟨a + u, ⟨u,hu,rfl⟩, a + v, ⟨v,hv,rfl⟩, add_add_add_comm a u a v⟩

private theorem image_overlap {e : E n ≃L[ℝ] E n}
    (he : ∀ S : Set (E n), volume.real (e '' S) = volume.real S)
    (a z : E n) (X Y : ConvexBody (E n)) :
    volume.real ((↑(a +ᵥ X.map e.toContinuousLinearMap) : Set (E n)) ∩
      (z +ᵥ (↑(a +ᵥ Y.map e.toContinuousLinearMap) : Set (E n)))) =
      volume.real ((X : Set (E n)) ∩ (e.symm z +ᵥ (Y : Set (E n)))) := by
  rw [coe_vadd, coe_vadd, coe_map, coe_map, vadd_comm z a, ← vadd_set_inter,
    ← he ((X : Set (E n)) ∩ _), image_inter e.injective, image_vadd_distrib,
    e.apply_symm_apply, Measure.real, measure_vadd]
  rfl

private theorem min_limit {P : ℕ → Bodies n} {X Y Z : ℕ → ConvexBody (E n)}
    (hp : ∀ i, (G.data w).Minimizer w n (P i))
    (h : ∀ i, Position (P i) (X i) (Y i) (Z i))
    (e : ℕ → E n ≃L[ℝ] E n) (he : ∀ i (S : Set (E n)), volume.real (e i '' S) = volume.real S)
    (a : E n) (ha : Tendsto (fun i => a +ᵥ (X i).map (e i).toContinuousLinearMap) atTop (𝓝 K))
    (hb : Tendsto (fun i => a +ᵥ (Y i).map (e i).toContinuousLinearMap) atTop (𝓝 L))
    (hf : Tendsto (fun i => a +ᵥ (Z i).map (e i).toContinuousLinearMap) atTop (𝓝 C))
    (h0 : (0 : E n) ∈ interior (C : Set (E n))) :
    ∃ Q : Bodies n, (G.data w).Minimizer w n Q ∧ Position Q K L C := by
  have hi (i : ℕ) :
      (↑(a +ᵥ (Z i).map (e i).toContinuousLinearMap) : Set (E n)) =
      (↑(a +ᵥ (X i).map (e i).toContinuousLinearMap) : Set (E n)) ∩
        (↑(a +ᵥ (Y i).map (e i).toContinuousLinearMap) : Set (E n)) := by
    rw [coe_vadd, coe_vadd, coe_vadd, coe_map, coe_map, coe_map, (h i).inter,
      image_inter (show Function.Injective (e i).toContinuousLinearMap from (e i).injective),
      vadd_set_inter]
  obtain ⟨Q,hq,hint,hu⟩ := limit_pair ha hb hf h0 hi
    (fun i => (image_vol (he i) a (Z i)).trans (h i).unit)
    (fun i z => (image_overlap (he i) a z (X i) (Y i)).trans_le ((h i).maximum _))
  refine ⟨Q, ⟨hint,hu,?_⟩, hq⟩
  have hx : Tendsto (fun i => volume.real (P i).K) atTop (𝓝 (volume.real Q.K)) := by
    rw [← hq.left]
    exact (vol_limit ha).congr fun i => (image_vol (he i) a _).trans (h i).left
  have hy : Tendsto (fun i => volume.real (P i).L) atTop (𝓝 (volume.real Q.L)) := by
    rw [← hq.right]
    exact (vol_limit hb).congr fun i => (image_vol (he i) a _).trans (h i).right
  have hs : Tendsto (fun i => (P i).volumes.sumVol) atTop (𝓝 Q.volumes.sumVol) := by
    rw [← hq.sum]
    exact (vol_limit (ha.add hb)).congr fun i => (image_sum_vol (he i) a _ _).trans (h i).sum
  have hm : Tendsto (fun i => (P i).volumes.maxVol) atTop (𝓝 Q.volumes.maxVol) := by
    change Tendsto _ _ (𝓝 Q.M)
    rw [hu]
    exact tendsto_const_nhds.congr fun i => (hp i).normalized.symm
  have hd : Tendsto (fun i => (P i).volumes.prodVol) atTop (𝓝 Q.volumes.prodVol) := hx.mul hy
  have hlim : Tendsto (fun i => (P i).volumes.quotient w n) atTop
      (𝓝 (Q.volumes.quotient w n)) :=
    ((hs.const_mul _).mul (hm.rpow_const (Or.inl Q.posM.ne'))).div
      (hd.rpow_const (Or.inl Q.volumes.prod_pos.ne'))
      (Real.rpow_pos_of_pos Q.volumes.prod_pos _).ne'
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun i => (hp i).attained) hlim

end WidthFrame


open WidthFrame

/-- Compactness modulo volume-preserving affine maps for normalized
minimizers with bounded integrated image width. The same translation
works on the entire subsequence and for all three bodies. -/
theorem widthCompact (hn : 1 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    {P : ℕ → Bodies n} {K L C : ℕ → ConvexBody (E n)} (T : ℕ → E n →L[ℝ] E r)
    (hp : ∀ i, (G.data w).Minimizer w n (P i))
    (h : ∀ i, Position (P i) (K i) (L i) (C i)) (hb : ∀ i, W (T i) (C i) ≤ b) :
    ∃ (φ : ℕ → ℕ) (e : ℕ → E n ≃L[ℝ] E n) (a : E n) (P₀ : Bodies n)
      (K₀ L₀ C₀ : ConvexBody (E n)) (T₀ : E n →L[ℝ] E r),
      StrictMono φ ∧ (∀ i (S : Set (E n)), volume.real (e i '' S) = volume.real S) ∧
      (G.data w).Minimizer w n P₀ ∧ Position P₀ K₀ L₀ C₀ ∧
      Tendsto (fun i => a +ᵥ (K (φ i)).map (e i).toContinuousLinearMap) atTop (𝓝 K₀) ∧
      Tendsto (fun i => a +ᵥ (L (φ i)).map (e i).toContinuousLinearMap) atTop (𝓝 L₀) ∧
      Tendsto (fun i => a +ᵥ (C (φ i)).map (e i).toContinuousLinearMap) atTop (𝓝 C₀) ∧
      Tendsto (fun i => (T (φ i)).comp (e i).symm.toContinuousLinearMap) atTop (𝓝 T₀) := by
  obtain ⟨D, hD, hframe⟩ := frames G hw hw' hn
  choose e he hd using fun i => hframe (hp i) (h i)
  let X (i : ℕ) := (K i).map (e i).toContinuousLinearMap
  let Y (i : ℕ) := (L i).map (e i).toContinuousLinearMap
  let Z (i : ℕ) := (C i).map (e i).toContinuousLinearMap
  have hsub (i : ℕ) : (X i : Set (E n)) ⊆ D ∧ (Y i : Set (E n)) ⊆ D ∧
      (Z i : Set (E n)) ⊆ D := by
    have hz := interior_subset (h i).inside
    rw [(h i).inter] at hz
    have hs := hd i
    rw [coe_add] at hs
    have hx : (K i : Set (E n)) ⊆ (K i : Set (E n)) + (L i : Set (E n)) :=
      fun x hmem => ⟨x,hmem,0,hz.2,add_zero _⟩
    have hy : (L i : Set (E n)) ⊆ (K i : Set (E n)) + (L i : Set (E n)) :=
      fun x hmem => ⟨0,hz.1,x,hmem,zero_add _⟩
    have hc := (h i).inter.subset.trans (inter_subset_left.trans hx)
    unfold X Y Z
    rw [coe_map, coe_map, coe_map]
    exact ⟨(image_mono hx).trans hs,(image_mono hy).trans hs,(image_mono hc).trans hs⟩
  obtain ⟨A,B,F,φ,hφ,hX,hY,hZ⟩ := triple_subseq hD X Y Z
    (fun i => (hsub i).1) (fun i => (hsub i).2.1) (fun i => (hsub i).2.2)
  have hunit : volume.real (F : Set (E n)) = 1 := by
    apply unit_limit hZ
    intro i
    change volume.real (↑((C (φ i)).map (e (φ i)).toContinuousLinearMap) : Set (E n)) = 1
    rw [coe_map]
    exact (he (φ i) _).trans (h (φ i)).unit
  have hfull := full_dim hunit
  let U (i : ℕ) := (T i).comp (e i).symm.toContinuousLinearMap
  have hwid (i : ℕ) : W (U i) (Z i) ≤ b :=
    (W_pull (e i) (T i) (C i)).trans_le (hb i)
  obtain ⟨T₀,ψ,hψ,hT⟩ := operator_subseq hZ hfull (U ∘ φ) (fun i => hwid (φ i))
  obtain ⟨a,ha⟩ := hfull
  have h0 : (0 : E n) ∈ interior (↑(-a +ᵥ F) : Set (E n)) := by
    rw [coe_vadd,interior_vadd]
    exact mem_vadd_set.mpr ⟨a,ha,neg_add_cancel _⟩
  let θ := φ ∘ ψ
  have hx := translate_tendsto (hX.comp hψ.tendsto_atTop) (-a)
  have hy := translate_tendsto (hY.comp hψ.tendsto_atTop) (-a)
  have hz := translate_tendsto (hZ.comp hψ.tendsto_atTop) (-a)
  obtain ⟨P₀,hp₀,h₀⟩ := min_limit (P := P ∘ θ) (X := K ∘ θ) (Y := L ∘ θ) (Z := C ∘ θ)
    (fun i => hp (θ i)) (fun i => h (θ i)) (e ∘ θ) (fun i => he (θ i)) (-a) hx hy hz h0
  exact ⟨θ,e ∘ θ,-a,P₀,-a +ᵥ A,-a +ᵥ B,-a +ᵥ F,T₀,hφ.comp hψ,fun i => he (θ i),
    hp₀,h₀,hx,hy,hz,hT⟩

end Dar
