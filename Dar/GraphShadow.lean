module

public import Dar.GraphPrism
public import Dar.Disintegration

@[expose] public section

/-!
# Vertical fibres of a prism

A set of supporting points with positive vertical normal component
projects injectively. Its vertical extrusion through a unit interval
has the same volume as its orthogonal projection.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n : ℕ} {K : ConvexBody (E n)} {e : U n} {x y : E n} {S : Set (E n)}

noncomputable abbrev base (e : U n) := (ℝ ∙ e.val)ᗮ

noncomputable abbrev project (e : U n) := (base e).orthogonalProjectionOnto

theorem decompose (e : U n) (x : E n) :
    (project e x).val + ⟪e.val,x⟫ • e.val = x := by
  rw [project,Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ (mem_sphere_zero_iff_norm.mp e.property),
    sub_add_cancel]

theorem project_add (e : U n) (x : E n) (r : ℝ) :
    project e (x+r • e.val) = project e x := by
  have he : project e e.val = 0 :=
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self _))
  rw [map_add,map_smul,he,smul_zero,add_zero]

theorem project_point (e : U n) (z : base e) (r : ℝ) :
    project e (z.val+r • e.val) = z :=
  (project_add e z.val r).trans (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z)

def Upper (K : ConvexBody (E n)) (e : U n) (S : Set (E n)) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∃ u : U n, (u,x) ∈ bundle K ∧ 0 < ⟪u.val,e.val⟫

theorem Upper.frontier (h : Upper K e S) : S ⊆ frontier (K : Set (E n)) := by
  intro x hx
  obtain ⟨_,hu,_⟩ := h hx
  exact (mem_bundle_iff.mp hu).mem_frontier

theorem Upper.height (h : Upper K e S) (hx : x ∈ S) (hy : y ∈ S)
    (he : project e x = project e y) : ⟪e.val,y⟫ ≤ ⟪e.val,x⟫ := by
  obtain ⟨u,hu,hp⟩ := h hx
  have hh : ⟪u.val,y⟫ ≤ ⟪u.val,x⟫ :=
    (mem_bundle_iff.mp hu).inner_le (K.isClosed.frontier_subset (h.frontier hy))
  have hd (z : E n) : ⟪u.val,z⟫ = ⟪u.val,(project e z).val⟫ + ⟪e.val,z⟫*⟪u.val,e.val⟫ := by
    rw [← real_inner_smul_right,← inner_add_right,decompose]
  rw [hd y,hd x,he] at hh
  exact le_of_mul_le_mul_right (le_of_add_le_add_left hh) hp

theorem Upper.inj (h : Upper K e S) : InjOn (project e) S := by
  intro x hx y hy he
  have hd := le_antisymm (h.height hy hx he.symm) (h.height hx hy he)
  exact (decompose e x).symm.trans (by rw [he,hd,decompose])

def prism (e : U n) (S : Set (E n)) : Set (E n) :=
  {y | ∃ x ∈ S, ∃ r ∈ Ioc (0:ℝ) 1, x+r • e.val = y}

theorem Upper.prism_eq (h : Upper K e S) (hx : x ∈ S) (hy : y ∈ S) {r t : ℝ}
    (he : x+r • e.val = y+t • e.val) : x = y ∧ r = t := by
  have he' := congrArg (project e) he
  rw [project_add,project_add] at he'
  obtain rfl := h.inj hx hy he'
  exact ⟨rfl,smul_left_injective ℝ (ne_zero_of_mem_unit_sphere e) (add_left_cancel he)⟩

theorem Upper.prism_measurable (h : Upper K e S) (hm : MeasurableSet S) :
    MeasurableSet (prism e S) := by
  let f := fun z : E n × ℝ => z.1+z.2 • e.val
  have he : prism e S = f '' (S ×ˢ Ioc (0:ℝ) 1) := by
    ext y
    constructor
    · rintro ⟨x,hx,r,hr,rfl⟩
      exact ⟨(x,r),⟨hx,hr⟩,rfl⟩
    · rintro ⟨⟨x,r⟩,⟨hx,hr⟩,rfl⟩
      exact ⟨x,hx,r,hr,rfl⟩
  rw [he]
  refine (hm.prod measurableSet_Ioc).image_of_continuousOn_injOn
    (show Continuous f by unfold f; fun_prop).continuousOn ?_
  rintro ⟨x,r⟩ hx ⟨y,t⟩ hy he
  exact Prod.ext (h.prism_eq hx.1 hy.1 he).1 (h.prism_eq hx.1 hy.1 he).2

private theorem Upper.prism_height (h : Upper K e S) (hx : x ∈ S) :
    {r : ℝ | (project e x).val + r • e.val ∈ prism e S} =
      ⟪e.val,x⟫ +ᵥ Ioc (0:ℝ) 1 := by
  ext r
  constructor
  · rintro ⟨y,hy,t,ht,he⟩
    have he' := congrArg (project e) he
    rw [project_add,project_point] at he'
    obtain rfl := h.inj hy hx he'
    refine ⟨t,ht,?_⟩
    change ⟪e.val,y⟫ + t = r
    apply smul_left_injective ℝ (ne_zero_of_mem_unit_sphere e)
    dsimp only
    apply add_left_cancel (a := (project e y).val)
    rw [add_smul,← add_assoc,decompose,he]
  · rintro ⟨t,ht,rfl⟩
    refine ⟨x,hx,t,ht,?_⟩
    change x+t • e.val = (project e x).val + (⟪e.val,x⟫+t) • e.val
    rw [add_smul,← add_assoc,decompose]

theorem Upper.volume_prism (h : Upper K e S) (hm : MeasurableSet S) :
    volume (prism e S) = volume (project e '' S) := by
  let A := project e '' S
  have ha : MeasurableSet A := hm.image_of_continuousOn_injOn (project e).continuous.continuousOn h.inj
  have hp := h.prism_measurable hm
  let r : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ e.val) := LinearIsometryEquiv.toSpanUnitSingleton e.val
    (mem_sphere_zero_iff_norm.mp e.property)
  rw [Schwarz.volume_by_sections (ℝ ∙ e.val) hp,← one_mul (volume A),← lintegral_indicator_const ha]
  apply lintegral_congr
  intro z
  have hf : MeasurableSet {y : ℝ ∙ e.val | z.val + y.val ∈ prism e S} :=
    hp.preimage (measurable_const.add measurable_subtype_coe)
  rw [← r.measurePreserving.measure_preimage hf.nullMeasurableSet]
  change volume {t : ℝ | z.val+t • e.val ∈ prism e S} = A.indicator (fun _ => 1) z
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    obtain ⟨x,hx,rfl⟩ := hz
    rw [h.prism_height hx,measure_vadd,Real.volume_Ioc,sub_zero,ENNReal.ofReal_one]
  rw [indicator_of_notMem hz]
  have he : {t : ℝ | z.val+t • e.val ∈ prism e S} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro t ⟨x,hx,s,_,he⟩
    have he' := congrArg (project e) he
    rw [project_add,project_point] at he'
    exact hz ⟨x,hx,he'⟩
  rw [he,measure_empty]

end Dar.Boundary.Chart
