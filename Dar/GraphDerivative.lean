module

public import Dar.GraphHeight
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

/-!
# First derivatives of a section profile
-/

open Set ConvexBody Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary.Chart
open Competitor

variable {j : ℕ} {e v : U j} {K : ConvexBody (E j)} {y : E j} {x : base e}

theorem roof_frontier (hx : x ∈ project e '' (K : Set (E j))) :
    roof e K x ∈ frontier (K : Set (E j)) := by
  obtain ⟨hz,he,hm⟩ := roof_spec hx
  refine ⟨subset_closure hz,?_⟩
  intro hi
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have h₁ := hm (roof e K x+(r/2) • e.val) (hb ?_) ((project_add _ _ _).trans he)
  · rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp e.property,one_pow,mul_one] at h₁
    linarith
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity),
    mem_sphere_zero_iff_norm.mp e.property,mul_one]
  linarith

noncomputable def roofAt (e : U j) (K : ConvexBody (E j)) (y : E j) (x : base e) :=
  roof e K (x+project e y)

theorem roofAt_zero (hy : (v,y) ∈ bundle K) (hp : 0 < ⟪v.val,e.val⟫) :
    roofAt e K y 0 = y := by
  rw [roofAt,zero_add,roof_eq hy hp]

theorem roofAt_frontier (hx : x ∈ shadow e K y) :
    roofAt e K y x ∈ frontier (K : Set (E j)) := roof_frontier hx

theorem roofAt_continuous (hp : 0 < ⟪v.val,e.val⟫) (hx : x ∈ interior (shadow e K y)) :
    ContinuousAt (roofAt e K y) x := by
  have hh := (height_convex K y hp).continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
  apply (((incline e v).continuous.continuousAt.sub
    (hh.smul (continuousAt_const (y := e.val)))).add continuousAt_const).congr
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with z hz
  exact (sub_eq_iff_eq_add.mp (graph_displacement hp hz)).symm

variable [NeZero j]

theorem roofAt_steep (hi : (interior (K : Set (E j))).Nonempty)
    (hr : Regular K) (hp : 0 < ⟪v.val,e.val⟫) (hx : x ∈ interior (shadow e K y))
    {δ : ℝ} (hδ : δ < ⟪(normal K (roofAt e K y x)).val,e.val⟫) :
    ∀ᶠ a in 𝓝 x, a ∈ shadow e K y ∧ δ < ⟪(normal K (roofAt e K y a)).val,e.val⟫ := by
  have hx' : ∀ᶠ z in 𝓝 x, z ∈ shadow e K y := mem_interior_iff_mem_nhds.mp hx
  have hc : Tendsto (roofAt e K y) (𝓝 x) (𝓝[frontier (K : Set (E j))] (roofAt e K y x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨roofAt_continuous hp hx,
      hx'.mono fun _ hz => roofAt_frontier hz⟩
  have hn := (hr.continuous_normal hi _ (roofAt_frontier (interior_subset hx))).tendsto.comp hc
  have h : Tendsto (fun z => ⟪(normal K (roofAt e K y z)).val,e.val⟫) (𝓝 x)
      (𝓝 ⟪(normal K (roofAt e K y x)).val,e.val⟫) :=
    (continuous_subtype_val.continuousAt.tendsto.comp hn).inner tendsto_const_nhds
  exact hx'.and (h.eventually (lt_mem_nhds hδ))

theorem roofAt_deriv (hi : (interior (K : Set (E j))).Nonempty)
    (hr : Regular K) (hp : 0 < ⟪v.val,e.val⟫) (hx : x ∈ interior (shadow e K y))
    (hpos : 0 < ⟪(normal K (roofAt e K y x)).val,e.val⟫) :
    HasFDerivAt (roofAt e K y) (incline e (normal K (roofAt e K y x))) x := by
  obtain ⟨δ,hδ,h'⟩ := exists_between hpos
  let S := patch K {u | δ < ⟪u.val,e.val⟫}
  have hs : Steep K e S δ := by
    rintro z ⟨u,hu,hz⟩
    exact ⟨u,hz,le_of_lt hu⟩
  let b := fun a : base e => a.val + (project e y).val
  have he : ∀ᶠ a in 𝓝 x, b a ∈ cylinder e S ∧ footPoint e S (b a) = roofAt e K y a := by
    filter_upwards [roofAt_steep hi hr hp hx h'] with a ⟨ha,hl⟩
    have hmem : roofAt e K y a ∈ S :=
      ⟨_,hl,mem_bundle_iff.mpr (normal_spec hi (roofAt_frontier ha))⟩
    have hb : b a = roofAt e K y a + (-⟪e.val,roofAt e K y a⟫) • e.val := by
      have h := decompose e (roofAt e K y a)
      rw [roofAt,(roof_spec ha).2.1] at h
      rw [neg_smul,← sub_eq_add_neg]
      exact (eq_sub_iff_add_eq.mpr h)
    rw [hb]
    exact ⟨⟨_,hmem,_,rfl⟩,(hs.upper hδ).foot_eq hmem _⟩
  have hb : HasFDerivAt b (base e).subtypeL x :=
    (base e).subtypeL.hasFDerivAt.add_const _
  have h := (hs.deriv hδ hi hr he.self_of_nhds.1).comp_hasFDerivAt x hb
    (he.mono fun _ h => h.1)
  rw [he.self_of_nhds.2] at h
  exact h.congr_of_eventuallyEq (he.mono fun _ h => h.2.symm)

theorem height_grad (hi : (interior (K : Set (E j))).Nonempty)
    (hr : Regular K) (hp : 0 < ⟪v.val,e.val⟫) (hx : x ∈ interior (shadow e K y))
    (hpos : 0 < ⟪(normal K (roofAt e K y x)).val,e.val⟫) :
    HasGradientAt (height e v K y) (tilt e v K y x) x := by
  have hd := roofAt_deriv hi hr hp hx hpos
  let b := ⟪v.val,e.val⟫⁻¹ • innerSL ℝ v.val
  have h := b.hasFDerivAt.comp x (hd.const_sub y)
  have he : height e v K y = b ∘ fun z => y - roofAt e K y z := by
    ext z
    simp [b,height,roofAt,div_eq_inv_mul]
  rw [hasGradientAt_iff_hasFDerivAt,he]
  convert h using 1
  apply ContinuousLinearMap.ext
  intro z
  change ⟪slope e (normal K (roofAt e K y x))-slope e v,z⟫ =
    ⟪v.val,e.val⟫⁻¹ * ⟪v.val,-incline e (normal K (roofAt e K y x)) z⟫
  rw [inner_sub_left,slope_inner,slope_inner,inner_neg_right,incline_apply,
    inner_sub_right,real_inner_smul_right]
  field_simp
  ring

end Dar.Boundary.Chart
