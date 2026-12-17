module

public import Dar.SectionOffset
public import Dar.PrismChange
public import Dar.EllipsoidTrace

@[expose] public section

/-!
# The displacement by an ellipsoid in the section plane
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart.Frame
open Competitor

variable {n j : ℕ} {F : Frame n j} {K Y : ConvexBody (E n)}
  {s δ : ℝ} {u : U n} {A : Set (U n)} {D : Set F.Vᗮ}
  {T : E j →L[ℝ] E j} {x : E n} {S : Set (E n)}

noncomputable def motion (F : Frame n j) (Y : ConvexBody (E n))
    (T : E j →L[ℝ] E j) (x : E n) :=
  F.lift (Ellipsoid.point T (F.part (gauss Y x)))

theorem motion_eq (hs : 0 < s) (hk : K = Y+s • unitBall n) (hx : (u,x) ∈ bundle K)
    (hu : F.part u.val ≠ 0) :
    F.motion Y T x = F.lift (Ellipsoid.point T (F.direction u).val) := by
  rw [hk] at hx
  rw [motion,gauss_eq hs hx,Ellipsoid.point,Ellipsoid.point]
  nth_rw 1 [← F.recover u]
  rw [map_smul,NormedSpace.normalize_smul_of_pos (norm_pos_iff.mpr hu)]

theorem motion_face (hs : 0 < s) (hk : K = Y+s • unitBall n) (hx : (u,x) ∈ bundle K)
    (hu : F.part u.val ≠ 0) (h : Function.Injective T) :
    exposed (F.flat (Ellipsoid.body T)) u = {F.motion Y T x} := by
  rw [exposed_flat hu,motion_eq hs hk hx hu]
  have ht := Ellipsoid.nonzero h (F.direction u)
  have he : exposed (Ellipsoid.body T) (F.direction u) = {Ellipsoid.point T (F.direction u).val} := by
    ext y
    exact ⟨fun hy => Ellipsoid.unique ht hy,fun hy => (mem_singleton_iff.mp hy).symm ▸
      (show Ellipsoid.point T (F.direction u).val ∈ exposed _ _ from Ellipsoid.supporting ht)⟩
  rw [he,image_singleton]

theorem motion_bundle (hs : 0 < s) (hk : K = Y+s • unitBall n) (hx : (u,x) ∈ bundle K)
    (hu : F.part u.val ≠ 0) (h : Function.Injective T) :
    (u,x+F.motion Y T x) ∈ bundle (K + F.flat (Ellipsoid.body T)) := by
  change _ ∈ exposed _ _
  rw [exposed_add,motion_face hs hk hx hu h]
  exact ⟨x,hx,_,rfl,rfl⟩

theorem motion_inj (hs : 0 < s) (hk : K = Y+s • unitBall n) (h : Function.Injective T)
    (hu : Upper K F.axis S) : InjOn (fun x => x+F.motion Y T x) S := by
  intro x hx y hy he
  obtain ⟨u,hx,hu'⟩ := hu hx
  obtain ⟨v,hy,hv'⟩ := hu hy
  have hc : Regular (K + F.flat (Ellipsoid.body T)) := by
    rw [hk,add_right_comm]
    exact regular_parallel _ hs
  have h₁ := (F.direction_pos hu').1
  have h₂ := (F.direction_pos hv').1
  have hz := motion_bundle hs hk hx h₁ h
  dsimp only at he
  rw [he] at hz
  have huv := hc hz (motion_bundle hs hk hy h₂ h)
  rw [motion_eq hs hk hx h₁,motion_eq hs hk hy h₂,huv] at he
  exact add_right_cancel he

theorem motion_image (hs : 0 < s) (hk : K = Y+s • unitBall n) (h : Function.Injective T)
    (he : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫) (D : Set F.Vᗮ) :
    (fun x => x+F.motion Y T x) '' (patch K A ∩ F.index ⁻¹' D) =
      patch (K + F.flat (Ellipsoid.body T)) A ∩ F.index ⁻¹' D := by
  ext z
  constructor
  · rintro ⟨x,⟨⟨u,hu,hx⟩,hd⟩,rfl⟩
    exact ⟨⟨u,hu,motion_bundle hs hk hx (F.direction_pos (he u hu)).1 h⟩,
      by simpa [motion] using hd⟩
  · rintro ⟨⟨u,hu,hz⟩,hd⟩
    change z ∈ exposed _ _ at hz
    rw [exposed_add] at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    rw [motion_face hs hk hx (F.direction_pos (he u hu)).1 h] at hy
    obtain rfl := mem_singleton_iff.mp hy
    exact ⟨x,⟨⟨u,hu,hx⟩,by simpa [motion] using hd⟩,rfl⟩

theorem motion_lipschitz (hs : 0 < s) (hk : K = Y+s • unitBall n) (h : Function.Injective T)
    (hS : Steep K F.axis S δ) (hδ : 0 < δ) :
    ∃ c, LipschitzOnWith c (F.motion Y T) S := by
  let B := {z : E n | z ∈ U n ∧ δ ≤ ⟪z,F.axis.val⟫}
  have hb : IsCompact B := by
    change IsCompact (U n ∩ {z : E n | δ ≤ ⟪z,F.axis.val⟫})
    exact (isCompact_sphere _ _).inter_right (isClosed_le continuous_const
      (show Continuous (fun z : E n => ⟪z,F.axis.val⟫) by fun_prop))
  have hl : ∃ c, LipschitzOnWith c (Ellipsoid.point T ∘ F.part) B := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hb
    intro z hz
    have ht : T (F.part z) ≠ 0 := by
      rw [← map_zero T]
      exact h.ne (F.direction_pos (u := ⟨z,hz.1⟩) (hδ.trans_le hz.2)).1
    have hf : ContDiffAt ℝ 1 (Ellipsoid.point T) (F.part z) := by
      have hg : ContDiffAt ℝ 1 (fun y => ‖T y‖) (F.part z) := T.contDiff.contDiffAt.norm ℝ ht
      exact (ContinuousLinearMap.adjoint T).contDiff.contDiffAt.comp _
        ((hg.inv (norm_ne_zero_iff.mpr ht)).smul T.contDiff.contDiffAt)
    obtain ⟨c,R,hr,hc⟩ := (hf.comp z F.part.contDiff.contDiffAt).exists_lipschitzOnWith
    exact ⟨c,R,mem_nhdsWithin_of_mem_nhds hr,hc⟩
  obtain ⟨c,hc⟩ := hl
  have hm : MapsTo (gauss Y) S B := by
    intro x hx
    obtain ⟨u,hx,hu⟩ := hS hx
    rw [hk] at hx
    rw [gauss_eq hs hx]
    exact ⟨u.property,hu⟩
  have hg : LipschitzOnWith ‖s⁻¹‖₊ (gauss Y) S := by
    have he : EqOn (gauss Y) (rollingNormal Y s) S := by
      intro x hx
      obtain ⟨u,hx,_⟩ := hS hx
      rw [hk] at hx
      rw [gauss_eq hs hx,rollingNormal_eq hs hx]
    intro x hx y hy
    rw [he hx,he hy]
    exact rollingNormal_lipschitz Y s x y
  exact ⟨_,F.lift.isometry.lipschitzWith.comp_lipschitzOnWith (hc.comp hg hm)⟩



noncomputable def displacement (F : Frame n j) (T : E j →L[ℝ] E j)
    (u : U n) (W : E n →L[ℝ] E n) :=
  F.lift.toContinuousLinearMap.comp ((Ellipsoid.radius T (F.part u.val)).comp (F.part.comp W))

theorem motion_deriv (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (h : Function.Injective T) (hx : (u,x) ∈ bundle K) (hu : F.part u.val ≠ 0)
    (hd : DifferentiableAt ℝ (gauss Y) x) :
    HasFDerivAt (F.motion Y T) (F.displacement T u (shape Y x)) x ∧
    ∀ v, ⟪u.val,F.displacement T u (shape Y x) v⟫ = 0 := by
  have ht : T (F.part u.val) ≠ 0 := by rw [← map_zero T]; exact h.ne hu
  constructor
  · rw [hk] at hx
    have hp : HasFDerivAt (Ellipsoid.point T) (Ellipsoid.radius T (F.part u.val))
        (F.part (gauss Y x)) := by
      rw [gauss_eq hs hx]
      exact Ellipsoid.point_deriv ht
    have hc := hp.comp x (F.part.hasFDerivAt.comp x hd.hasFDerivAt)
    exact F.lift.toContinuousLinearMap.hasFDerivAt.comp x hc
  · intro v
    change ⟪u.val,F.lift (Ellipsoid.radius T (F.part u.val) (F.part (shape Y x v)))⟫ = 0
    rw [← F.part_inner,Ellipsoid.radius_tangent ht]

variable [NeZero n]

theorem motion_volume (hn : 2 ≤ n)
    (hi : (interior (K : Set (E n))).Nonempty) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (h : Function.Injective T) (ha : MeasurableSet A) (hm : MeasurableSet D)
    (he : ∀ u ∈ A, δ ≤ ⟪u.val,F.axis.val⟫) (hδ : 0 < δ) :
    volume (prism F.axis (patch (K + F.flat (Ellipsoid.body T)) A ∩ F.index ⁻¹' D)) =
    ∫⁻ x in patch K A ∩ F.index ⁻¹' D,
      ENNReal.ofReal ⟪(normal K x).val,F.axis.val⟫ *
      ENNReal.ofReal |(ContinuousLinearMap.id ℝ _ +
        F.displacement T (normal K x) (shape Y x)).det| ∂surf K := by
  let S := patch K A ∩ F.index ⁻¹' D
  have hr : Regular K := hk.symm ▸ regular_parallel Y hs
  have hS : MeasurableSet S := (hr.measurable_patch hi ha).inter (hm.preimage F.index.continuous.measurable)
  have hu : Steep K F.axis S δ := by
    rintro x ⟨⟨u,hu,hx⟩,_⟩
    exact ⟨u,hx,he u hu⟩
  have he' : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫ := fun u hu => hδ.trans_le (he u hu)
  have hl : Upper (K + F.flat (Ellipsoid.body T)) F.axis ((fun x => x+F.motion Y T x) '' S) := by
    unfold S
    rw [motion_image hs hk h he']
    exact fun _ hx => upper_patch _ he' hx.1
  obtain ⟨c,hc⟩ := motion_lipschitz hs hk h hu hδ
  have hd : ∀ᵐ x ∂surf K, x ∈ S →
      HasFDerivAt (F.motion Y T) (F.displacement T (normal K x) (shape Y x)) x ∧
      ∀ v, ⟪(normal K x).val,F.displacement T (normal K x) (shape Y x) v⟫ = 0 := by
    have hd' : ∀ᵐ x ∂surf K, DifferentiableAt ℝ (gauss Y) x := by
      rw [hk] at hi ⊢
      exact gauss_ae_surf hn hs hi
    filter_upwards [hd'] with x hx hxs
    obtain ⟨u,hu,hx'⟩ := hxs.1
    rw [hr.normal_eq hi hx']
    exact motion_deriv hs hk h hx' (F.direction_pos (he' u hu)).1 hx
  have hh : ∀ᵐ x ∂surf K, x ∈ S → HasFDerivAt (F.motion Y T) (fderiv ℝ (F.motion Y T) x) x ∧
      ∀ v, ⟪(normal K x).val,fderiv ℝ (F.motion Y T) x v⟫ = 0 := by
    filter_upwards [hd] with x hx hxs
    rw [(hx hxs).1.fderiv]
    exact hx hxs
  have hm' : Measurable (fun x => (ContinuousLinearMap.id ℝ (E n) + fderiv ℝ (F.motion Y T) x).det) :=
    ContinuousLinearMap.continuous_det.measurable.comp
      (measurable_const.add (measurable_fderiv ℝ (F.motion Y T)))
  rw [← motion_image hs hk h he',hu.change hδ hS hn hi hr hl
    (motion_inj hs hk h (hu.upper hδ)) hc hm' hh]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae hd] with x hx hd'
  rw [(hd' hx).1.fderiv]



variable [NeZero j]

/-- Area transport and slicing for a summand parallel to the sections. -/
theorem motion_disintegrate (hn : 2 ≤ n) (hj : 2 ≤ j)
    (hi : (interior (K : Set (E n))).Nonempty) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (h : Function.Injective T) (ha : MeasurableSet A) (hm : MeasurableSet D)
    (he : ∀ u ∈ A, δ ≤ ⟪u.val,F.axis.val⟫) (hδ : 0 < δ) (hd : InjOn F.direction A) :
    (∫⁻ x in patch K A ∩ F.index ⁻¹' D,
      ENNReal.ofReal ⟪(normal K x).val,F.axis.val⟫ *
      ENNReal.ofReal |(ContinuousLinearMap.id ℝ _ +
        F.displacement T (normal K x) (shape Y x)).det| ∂surf K) =
    ∫⁻ t in D, mass (F.body K t + Ellipsoid.body T) F.vertical (F.represented K A t) := by
  classical
  let Z := F.flat (Ellipsoid.body T)
  have hk' : K+Z = (Y+Z)+s • unitBall n := by rw [hk,add_right_comm]
  have hz : (interior (↑(K+Z) : Set (E n))).Nonempty := by
    apply hi.mono (interior_mono _)
    intro x hx
    rw [coe_add]
    exact ⟨x,hx,_,mem_flat.mpr ⟨0,Ellipsoid.zero_mem T,rfl⟩,by simp⟩
  have hr : Regular (K+Z) := hk'.symm ▸ regular_parallel _ hs
  let S := patch (K+Z) A ∩ F.index ⁻¹' D
  have hS : MeasurableSet S := (hr.measurable_patch hz ha).inter (hm.preimage F.index.continuous.measurable)
  have he' : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫ := fun u hu => hδ.trans_le (he u hu)
  have hu : Upper (K+Z) F.axis S := fun _ hx => upper_patch _ he' hx.1
  rw [← motion_volume hn hi hs hk h ha hm he hδ,F.volume_slices (hu.prism_measurable hS),
    ← lintegral_indicator hm]
  apply lintegral_congr
  intro t
  rw [prism_slice]
  by_cases hc : t ∈ D
  · have heq : F.slice t S = F.slice t (patch (K+Z) A) := by
      ext x
      simp [slice,S,hc]
    rw [heq,indicator_of_mem hc,← prism_slice,F.slice_prism_volume hj hs hk' ha he' hd]
    unfold Z
    rw [represented_add_flat he']
    by_cases ht : F.Active K t
    · rw [ht.body_add_flat]
    have h₀ : F.represented K A t = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro _ ⟨u,⟨hu,y,hy⟩,rfl⟩
      exact ht (active_of_bundle hs hk hy (F.direction_pos (he' u hu)).1)
    simp [h₀,mass]
  have heq : F.slice t S = ∅ := by
    ext x
    simp [slice,S,hc]
  rw [heq,indicator_of_notMem hc]
  simp [prism]

end Dar.Boundary.Chart.Frame
