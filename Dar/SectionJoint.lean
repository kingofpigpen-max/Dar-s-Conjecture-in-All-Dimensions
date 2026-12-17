module

public import Dar.SectionTaylor

@[expose] public section

/-!
# Joint convexity of the transverse quadratic forms

The points in the parallel faces add with their parameter coordinates.
Taylor comparison applies on the entire set of differentiated contacts.
The resulting quadratic forms extend continuously from any dense such set.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} {F : Frame n j} {K L : ConvexBody (E n)} {u : U n}
  {x y z e : ℝ × F.Vᗮ} {a b c p q r : ℝ}

theorem blend_three (K L : ConvexBody (E n)) (ha : a ∈ Ioo (0:ℝ) 1)
    (hb : b ∈ Ioo (0:ℝ) 1) (hc : c ∈ Ioo (0:ℝ) 1)
    (hs : p*a+q*b+r*c ∈ Ioo (0:ℝ) 1)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (h : p+q+r = 1) :
    blend K L (p*a+q*b+r*c) =
      p • blend K L a + q • blend K L b + r • blend K L c := by
  apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
  intro u
  rw [innerSupportFun_add,innerSupportFun_add,innerSupportFun_smul hp.le,
    innerSupportFun_smul hq.le,innerSupportFun_smul hr.le]
  change Competitor.h _ u = p * Competitor.h _ u + q * Competitor.h _ u + r * Competitor.h _ u
  rw [blend_support _ _ ha,blend_support _ _ hb,blend_support _ _ hc,blend_support _ _ hs]
  linear_combination -Competitor.h K u * h

theorem blend_part (K L : ConvexBody (E n)) (ha : a ∈ Ioo (0:ℝ) 1) :
    ∃ (d : ℝ) (B : ConvexBody (E n)), 0 < d ∧ blend K L a = d • (K+L) + B := by
  refine ⟨(1-a)*a, (1-a)^2 • K + a^2 • L,mul_pos (sub_pos.mpr ha.2) ha.1,?_⟩
  apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
  intro u
  have ht := mul_pos (sub_pos.mpr ha.2) ha.1
  simp only [blend,innerSupportFun_add,innerSupportFun_smul ht.le,
    innerSupportFun_smul (sub_nonneg.mpr ha.2.le),innerSupportFun_smul ha.1.le,
    innerSupportFun_smul (sq_nonneg a),innerSupportFun_smul (sq_nonneg (1-a))]
  ring

namespace Frame

theorem foot_full (hf : (interior (F.foot (K+L) u)).Nonempty) (ha : a ∈ Ioo (0:ℝ) 1) :
    (interior (F.foot (blend K L a) u)).Nonempty := by
  obtain ⟨d,B,hd,he⟩ := blend_part K L ha
  rw [he,foot,exposed_add,Set.image_add]
  obtain ⟨v,hv⟩ := F.nonempty_foot B u
  have h₁ : (interior (F.foot (d • (K+L)) u)).Nonempty := by
    rw [foot_smul _ _ hd,interior_smul₀ hd.ne']
    exact hf.smul_set
  obtain ⟨w,hw⟩ := h₁
  exact ⟨w+v,(interior_maximal (add_subset_add interior_subset Subset.rfl)
    isOpen_interior.add_right) ⟨w,hw,v,hv,rfl⟩⟩

theorem domain_range (hf : (interior (F.foot (K+L) u)).Nonempty) (ha : a ∈ Ioo (0:ℝ) 1) :
    a ∈ Prod.fst '' F.domain K L u := by
  obtain ⟨v,hv⟩ := foot_full hf ha
  exact ⟨(a,v),mem_domain.mpr ⟨ha,hv⟩,rfl⟩

noncomputable def contact (F : Frame n j) (K L : ConvexBody (E n)) (u : U n) (z : ℝ × F.Vᗮ) :=
  F.locate (blend K L z.1) (u,z.2)

theorem contact_spec (hi : InjOn F.index (exposed (K+L) u)) (hz : z ∈ F.domain K L u) :
    F.contact K L u z ∈ exposed (blend K L z.1) u ∧ F.index (F.contact K L u z) = z.2 := by
  obtain ⟨ha,hz⟩ := mem_domain.mp hz
  exact locate_spec (inj_blend hi ha) (interior_subset hz)

theorem contact_three (hi : InjOn F.index (exposed (K+L) u))
    (hx : x ∈ F.domain K L u) (hy : y ∈ F.domain K L u)
    (he : e ∈ F.domain K L u) (hz : z ∈ F.domain K L u)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : p+q+r=1)
    (hc : p • x + q • y + r • e = z) :
    blend K L z.1 = p • blend K L x.1 + q • blend K L y.1 + r • blend K L e.1 ∧
    F.contact K L u z =
      p • F.contact K L u x + q • F.contact K L u y + r • F.contact K L u e := by
  have h₁ : p*x.1 + q*y.1 + r*e.1 = z.1 := congrArg Prod.fst hc
  have h₂ : p • x.2 + q • y.2 + r • e.2 = z.2 := congrArg Prod.snd hc
  have hm : blend K L z.1 = p • blend K L x.1 + q • blend K L y.1 + r • blend K L e.1 := by
    rw [←h₁]
    exact blend_three K L (mem_domain.mp hx).1 (mem_domain.mp hy).1 (mem_domain.mp he).1
      (h₁.symm ▸ (mem_domain.mp hz).1) hp hq hr hs
  refine ⟨hm,inj_blend hi (mem_domain.mp hz).1 (contact_spec hi hz).1 ?_ ?_⟩
  · rw [hm,exposed_add,exposed_add,exposed_smul _ _ hp,exposed_smul _ _ hq,exposed_smul _ _ hr]
    exact ⟨_,⟨_,⟨_,(contact_spec hi hx).1,rfl⟩,_,⟨_,(contact_spec hi hy).1,rfl⟩,rfl⟩,
      _,⟨_,(contact_spec hi he).1,rfl⟩,rfl⟩
  rw [map_add,map_add,map_smul,map_smul,map_smul,(contact_spec hi hx).2,(contact_spec hi hy).2,
    (contact_spec hi he).2,(contact_spec hi hz).2,h₂]

def Differentiated (F : Frame n j) (K L : ConvexBody (E n)) (u : U n) (z : ℝ × F.Vᗮ) :=
  ∃ W, AtPoint (blend K L z.1) u (F.contact K L u z) W

noncomputable def operator (F : Frame n j) (K L : ConvexBody (E n)) (u : U n) (z : ℝ × F.Vᗮ) :
    E n →L[ℝ] E n := by
  classical
  exact if h : F.Differentiated K L u z then h.choose else 0

theorem operator_spec (h : F.Differentiated K L u z) :
    AtPoint (blend K L z.1) u (F.contact K L u z) (F.operator K L u z) := by
  rw [operator,dite_eq_left h]
  exact h.choose_spec

noncomputable def sample (F : Frame n j) (K L : ConvexBody (E n)) (u : U n) (z : ℝ × F.Vᗮ) :=
  F.sectionShape u (F.operator K L u z)

theorem joint_extension (hi : InjOn F.index (exposed (K+L) u))
    (hd : F.domain K L u ⊆ closure (F.domain K L u ∩ {z | F.Differentiated K L u z})) :
    ∃ B : ℝ × F.Vᗮ → E j →L[ℝ] E j,
      Transverse.Joint (F.domain K L u) B ∧
      EqOn B (F.sample K L u) (F.domain K L u ∩ {z | F.Differentiated K L u z}) := by
  apply Transverse.extend_joint (F.open_domain K L u) (F.convex_domain K L u)
    inter_subset_left hd
  · exact fun z hz => F.sectionShape_pos u (operator_spec hz.2).positive
  intro z hz x hx y hy e he p q r hp hq hr hs hc v w
  obtain ⟨hm,hz'⟩ := contact_three hi hx.1 hy.1 he hz.1 hp hq hr hs hc
  exact three_section (operator_spec hx.2) (operator_spec hy.2) (operator_spec hz.2)
    (show F.contact K L u e ∈ blend K L e.1 from (contact_spec hi he).1.1)
    hp hq r hm hz' F v w

end Frame
end Dar.Boundary.Chart
