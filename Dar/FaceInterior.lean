module

public import Dar.FaceSections
public import TauCeti.Analysis.Convex.Intrinsic

@[expose] public section

/-!
# Relative interiors of exposed faces

The relative interiors form a Borel subset of the normal bundle.
For a parallel body this subset carries the whole boundary measure.
The nullity argument takes place in ambient dimension, followed by
transfer along the normal rays.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary
open Competitor Face

variable {n : ℕ} {Y B K : ConvexBody (E n)} {u : U n} {x : E n} {s : ℝ}

theorem Face.not_endpoint_of_intrinsic (hB : B ≤ Y)
    (hx : x ∈ intrinsicInterior ℝ (exposed Y u)) : (u,x) ∉ endpoint Y B := by
  intro he
  obtain ⟨y,hy,hy'⟩ := B.exists_mem_inner_eq_innerSupportFun u.val
  have hb : (u,y) ∈ bundle B := ⟨hy,hy'⟩
  have hyY : y ∈ exposed Y u := endpoint_shared hB he hb
  have hv : x-y ∈ (affineSpan ℝ (exposed Y u)).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan _ _ (intrinsicInterior_subset hx))
      (subset_affineSpan _ _ hyY)
  obtain ⟨t,ht,ht'⟩ := (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior
    hx hv).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  change 0 < t at ht'
  refine he.2.2 ⟨y,_,hb,ht,t/(1+t),1/(1+t),by positivity,by positivity,by field_simp; ring,?_⟩
  change (t/(1+t)) • y + (1/(1+t)) • (x + t • (x-y)) = x
  apply smul_right_injective (E n) (show (1+t) ≠ 0 by positivity)
  dsimp only
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ (by positivity),
    mul_div_cancel₀ _ (by positivity)]
  module

theorem measurable_intrinsic_exposed (Y : ConvexBody (E n)) :
    MeasurableSet {z : U n × E n | z.2 ∈ intrinsicInterior ℝ (exposed Y z.1)} := by
  have he : {z : U n × E n | z.2 ∈ intrinsicInterior ℝ (exposed Y z.1)} =
      bundle Y ∩ ⋂ (d : ℕ) (i : ℕ) (j : ℕ), (endpoint Y (transverse Y d i j))ᶜ := by
    ext ⟨u,x⟩
    simp only [Set.mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_compl_iff]
    exact ⟨fun h => ⟨show x ∈ exposed Y u from intrinsicInterior_subset h,
      fun _ _ _ => not_endpoint_of_intrinsic (sectionBody_le _ _ _) h⟩,
      fun h => intrinsic_of_sections h.1 h.2⟩
  rw [he]
  exact (bundle_closed Y).measurableSet.inter (MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => (measurable_endpoint _ _).compl)

theorem exposed_parallel (Y : ConvexBody (E n)) (u : U n) (hs : 0 ≤ s) :
    exposed (Y+s • unitBall n) u = s • u.val +ᵥ exposed Y u := by
  ext x
  constructor
  · intro hx
    obtain ⟨he,h⟩ := parallel_point hs (show (u,x) ∈ bundle _ from hx)
    exact ⟨_,h,(add_comm _ _).trans he.symm⟩
  · rintro ⟨y,hy,rfl⟩
    change (u,s • u.val+y) ∈ bundle _
    rw [add_comm (s • u.val) y]
    exact parallel_bundle hs hy

theorem intrinsic_exposed_parallel (Y : ConvexBody (E n)) (u : U n) (hs : 0 ≤ s) :
    intrinsicInterior ℝ (exposed (Y+s • unitBall n) u) =
      s • u.val +ᵥ intrinsicInterior ℝ (exposed Y u) := by
  rw [exposed_parallel Y u hs]
  exact (AffineEquiv.constVAdd ℝ (E n) (s • u.val)).intrinsicInterior_image _

variable [NeZero n]

theorem intrinsic_exposed_ae_volume (Y : ConvexBody (E n)) :
    ∀ᵐ x ∂volume, x ∉ Y →
      nearest Y x ∈ intrinsicInterior ℝ (exposed Y (gaussDirection Y x)) := by
  have he (d i j : ℕ) : ∀ᵐ x ∂volume, x ∉ exceptional Y (transverse Y d i j) :=
    compl_mem_ae_iff.mpr (exceptional_null (sectionBody_le _ _ _))
  filter_upwards [ae_all_iff.mpr (fun d => ae_all_iff.mpr (fun i => ae_all_iff.mpr (he d i)))]
    with x hx
  intro h
  have hp := core_pos_iff.mpr h
  exact intrinsic_of_sections (direction_bundle hp) (fun d i j hz => hx d i j ⟨hp,hz⟩)

theorem intrinsic_exposed_ae_surf (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 < s) (he : K = Y+s • unitBall n) :
    ∀ᵐ x ∂surf K, x ∈ intrinsicInterior ℝ (exposed K (normal K x)) := by
  subst K
  have ht : ∀ᵐ x ∂surf (Y+s • unitBall n),
      nearest Y x ∈ intrinsicInterior ℝ (exposed Y (gaussDirection Y x)) := by
    have hm : MeasurableSet {x : E n |
        nearest Y x ∈ intrinsicInterior ℝ (exposed Y (gaussDirection Y x))} := by
      change MeasurableSet ((fun x => (gaussDirection Y x,nearest Y x)) ⁻¹'
        {z : U n × E n | z.2 ∈ intrinsicInterior ℝ (exposed Y z.1)})
      exact (measurable_intrinsic_exposed Y).preimage
        ((measurable_gaussDirection Y).prodMk (nearest_lipschitz Y).continuous.measurable)
    refine ray_transfer hn hs hi (p := fun x =>
      nearest Y x ∈ intrinsicInterior ℝ (exposed Y (gaussDirection Y x)))
      hm (intrinsic_exposed_ae_volume Y) ?_
    intro u y hy t ht
    rw [direction_ray hy ht,direction_ray hy hs,nearest_ray hy ht.le,nearest_ray hy hs.le]
    exact id
  filter_upwards [ht,ae_frontier _] with x hx hf
  rw [gaussDirection_on_frontier hi hs rfl hf] at hx
  rw [intrinsic_exposed_parallel Y _ hs.le]
  obtain ⟨he,_⟩ := parallel_point hs.le (mem_bundle_iff.mpr (normal_spec hi hf))
  exact ⟨_,hx,(add_comm _ _).trans he.symm⟩

theorem intrinsic_exposed_ae_joint (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 < s) (he : K = Y+s • unitBall n) :
    ∀ᵐ z ∂joint K, z.2 ∈ intrinsicInterior ℝ (exposed K z.1) := by
  rw [joint]
  exact (ae_map_iff (ae_pair hn hi) (measurable_intrinsic_exposed K)).mpr
    (intrinsic_exposed_ae_surf hn hi hs he)

end Dar.Boundary
