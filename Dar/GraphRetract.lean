module

public import Dar.GraphProjection

@[expose] public section

/-!
# Vertical projection onto a graph patch

The projection along a fixed axis onto an upper patch is Lipschitz
when the vertical component of the outer normal stays positive. Its
derivative along any set of admissible lines is the projection onto
the tangent plane along the same axis.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n : ℕ} {K : ConvexBody (E n)} {e u : U n} {x y a b : E n}
  {S D : Set (E n)} {δ : ℝ}

def cylinder (e : U n) (S : Set (E n)) : Set (E n) :=
  {z | ∃ x ∈ S, ∃ r : ℝ, x+r • e.val = z}

noncomputable def footPoint (e : U n) (S : Set (E n)) (z : E n) : E n := by
  classical
  exact if h : z ∈ cylinder e S then h.choose else 0

theorem prism_subset : prism e S ⊆ cylinder e S := by
  rintro _ ⟨x,hx,r,_,rfl⟩
  exact ⟨x,hx,r,rfl⟩

theorem foot_spec (ha : a ∈ cylinder e S) :
    footPoint e S a ∈ S ∧ ∃ r : ℝ, footPoint e S a+r • e.val = a := by
  rw [footPoint,dite_eq_left ha]
  exact ha.choose_spec

theorem Upper.foot_eq (h : Upper K e S) (hx : x ∈ S) (r : ℝ) :
    footPoint e S (x+r • e.val) = x := by
  have ha := foot_spec (show x+r • e.val ∈ cylinder e S from ⟨_,hx,r,rfl⟩)
  exact (h.prism_eq ha.1 hx ha.2.choose_spec).1

noncomputable def tangent (e u : U n) : E n →L[ℝ] E n :=
  ContinuousLinearMap.id ℝ (E n) - (innerSL ℝ u.val).smulRight (⟪u.val,e.val⟫⁻¹ • e.val)

theorem tangent_apply (e u : U n) (v : E n) :
    tangent e u v = v - (⟪u.val,v⟫ / ⟪u.val,e.val⟫) • e.val := by
  rw [div_eq_mul_inv,← smul_smul]
  rfl

theorem tangent_axis (hp : 0 < ⟪u.val,e.val⟫) : tangent e u e.val = 0 := by
  rw [tangent_apply,div_self hp.ne',one_smul,sub_self]

theorem tangent_fixed (e : U n) (h : ⟪u.val,x⟫ = 0) : tangent e u x = x := by
  rw [tangent_apply,h,zero_div,zero_smul,sub_zero]

def Steep (K : ConvexBody (E n)) (e : U n) (S : Set (E n)) (δ : ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∃ u : U n, (u,x) ∈ bundle K ∧ δ ≤ ⟪u.val,e.val⟫

theorem Steep.upper (h : Steep K e S δ) (hδ : 0 < δ) : Upper K e S := by
  intro x hx
  obtain ⟨u,hu,hp⟩ := h hx
  exact ⟨u,hu,hδ.trans_le hp⟩

private theorem Steep.height_le (h : Steep K e S δ) (hδ : 0 < δ) (hx : x ∈ S) (hy : y ∈ S)
    (r s : ℝ) : r-s ≤ dist (x+r • e.val) (y+s • e.val) / δ := by
  by_cases hrs : r ≤ s
  · exact (sub_nonpos.mpr hrs).trans (div_nonneg dist_nonneg hδ.le)
  obtain ⟨u,hu,hp⟩ := h hx
  have hle := (mem_bundle_iff.mp hu).inner_le
    (K.isClosed.frontier_subset ((h.upper hδ).frontier hy))
  apply (le_div_iff₀ hδ).mpr
  refine (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr (le_of_not_ge hrs))).trans ?_
  rw [dist_eq_norm]
  have hi := real_inner_le_norm u.val (x+r • e.val-(y+s • e.val))
  rw [mem_sphere_zero_iff_norm.mp u.property,one_mul,inner_sub_right,
    inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right] at hi
  linarith only [hi,hle]

theorem Steep.lip (h : Steep K e S δ) (hδ : 0 < δ) :
    LipschitzOnWith ⟨1+δ⁻¹,by positivity⟩ (footPoint e S) (cylinder e S) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨x,hx,r,rfl⟩ _ ⟨y,hy,s,rfl⟩
  rw [(h.upper hδ).foot_eq hx,(h.upper hδ).foot_eq hy]
  have hh : |r-s| ≤ dist (x+r • e.val) (y+s • e.val) / δ :=
    abs_sub_le_iff.mpr ⟨h.height_le hδ hx hy _ _,by rw [dist_comm]; exact h.height_le hδ hy hx _ _⟩
  have he : x-y = (x+r • e.val-(y+s • e.val)) - (r-s) • e.val := by rw [sub_smul]; abel
  rw [dist_eq_norm x y,he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,mem_sphere_zero_iff_norm.mp e.property,mul_one,Real.norm_eq_abs,← dist_eq_norm]
  change _ ≤ (1+δ⁻¹)*_
  linarith only [show |r-s| ≤ dist (x+r • e.val) (y+s • e.val)*δ⁻¹ by rwa [← div_eq_mul_inv]]

theorem inner_error {v : U n} (hx : (u,x) ∈ bundle K) (hy : (v,y) ∈ bundle K) :
    |⟪u.val,y-x⟫| ≤ ‖v.val-u.val‖ * ‖y-x‖ := by
  have h₁ := (mem_bundle_iff.mp hx).inner_le hy.1
  have h₂ := (mem_bundle_iff.mp hy).inner_le hx.1
  refine le_trans ?_ (real_inner_le_norm (v.val-u.val) (y-x))
  rw [inner_sub_left,inner_sub_right,inner_sub_right,abs_of_nonpos (sub_nonpos.mpr h₁)]
  linarith

private theorem foot_error (ha : a ∈ cylinder e S) (hb : b ∈ cylinder e S)
    (hp : 0 < ⟪u.val,e.val⟫) :
    ‖footPoint e S b - footPoint e S a - tangent e u (b-a)‖ =
      |⟪u.val,footPoint e S b - footPoint e S a⟫| / ⟪u.val,e.val⟫ := by
  obtain ⟨r,hr⟩ := (foot_spec ha).2
  obtain ⟨s,hs⟩ := (foot_spec hb).2
  have he : tangent e u (b-a) = tangent e u (footPoint e S b - footPoint e S a) := by
    conv_lhs => rw [← hs,← hr]
    rw [map_sub,map_sub,map_add,map_add,map_smul,map_smul,tangent_axis hp,smul_zero,smul_zero,
      add_zero,add_zero]
  rw [he,tangent_apply,sub_sub_cancel,norm_smul,mem_sphere_zero_iff_norm.mp e.property,
    mul_one,Real.norm_eq_abs,abs_div,abs_of_pos hp]

variable [NeZero n]

theorem Steep.deriv (h : Steep K e S δ) (hδ : 0 < δ)
    (hi : (interior (K : Set (E n))).Nonempty) (hr : Regular K) (ha : a ∈ cylinder e S) :
    HasFDerivWithinAt (footPoint e S) (tangent e (normal K (footPoint e S a))) (cylinder e S) a := by
  let f := footPoint e S
  let u := normal K (f a)
  have hf := h.lip hδ
  have hg : ContinuousOn (fun b => (normal K (f b)).val) (cylinder e S) :=
    continuous_subtype_val.comp_continuousOn ((hr.continuous_normal hi).comp
      hf.continuousOn (fun _ hb => (h.upper hδ).frontier (foot_spec hb).1))
  obtain ⟨v,hv,hp⟩ := h (foot_spec ha).1
  have he : u = v := hr.normal_eq hi hv
  subst v
  have hu : 0 < ⟪u.val,e.val⟫ := hδ.trans_le hp
  refine hasFDerivWithinAt_iff_isLittleO.mpr (Asymptotics.IsLittleO.of_bound ?_)
  intro ε hε
  have hk : 0 < 1+δ⁻¹ := by positivity
  filter_upwards [self_mem_nhdsWithin,
    (hg a ha).tendsto.eventually (Metric.ball_mem_nhds _ (show 0 < ε*⟪u.val,e.val⟫/(1+δ⁻¹)
      by positivity))] with b hb hb'
  rw [dist_eq_norm] at hb'
  have hh := inner_error hv (mem_bundle_iff.mpr (normal_spec hi
    ((h.upper hδ).frontier (foot_spec hb).1)))
  rw [foot_error ha hb hu]
  refine (div_le_iff₀ hu).mpr (hh.trans ?_)
  have hd := hf.dist_le_mul b hb a ha
  rw [dist_eq_norm,dist_eq_norm] at hd
  have hmul := mul_le_mul hb'.le hd (norm_nonneg _) (by positivity)
  refine hmul.trans (le_of_eq ?_)
  change ε*⟪u.val,e.val⟫/(1+δ⁻¹) * ((1+δ⁻¹)*‖b-a‖) = _
  field_simp

end Dar.Boundary.Chart
