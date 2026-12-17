module

public import Dar.SectionForms
public import Dar.SectionFactor
public import Dar.FacetShape

@[expose] public section

/-!
# A single pullback on a whole family of faces
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} {F : Frame n j} {K L M Y : ConvexBody (E n)} {u : U n}
  {s a : ℝ} {x : E n}

theorem Frame.index_bijective (hi : InjOn F.index (exposed K u))
    (hf : (interior (F.foot K u)).Nonempty) :
    Function.Bijective (fun v : (affineSpan ℝ (exposed K u)).direction => F.index v.val) := by
  let V := (affineSpan ℝ (exposed K u)).direction
  constructor
  · intro v w he
    have hne : (exposed K u).Nonempty := K.exists_mem_inner_eq_innerSupportFun _
    obtain ⟨x,hx⟩ := hne.intrinsicInterior (Face.convex_exposed K u)
    have hp := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx (v-w).property
    obtain ⟨r,hr,hr'⟩ := ((hp.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    change 0 < r at hr'
    have hz : F.index (x+r • (v-w).val) = F.index x := by
      rw [map_add,map_smul,Submodule.coe_sub,map_sub,show F.index v.val = F.index w.val from he,
        sub_self,smul_zero,add_zero]
    have hv : r • (v-w).val = 0 := add_left_cancel
      (show x+r • (v-w).val = x+0 by rw [hi hr (intrinsicInterior_subset hx) hz,add_zero])
    exact sub_eq_zero.mp (Subtype.ext (show (v-w).val = 0 from
      (smul_eq_zero.mp hv).resolve_left hr'.ne'))
  intro q
  obtain ⟨t,ht⟩ := hf
  have hc : Continuous (fun r : ℝ => t + r • q) := by fun_prop
  have hq : ∀ᶠ r : ℝ in 𝓝[>] 0, t+r • q ∈ F.foot K u :=
    (hc.continuousAt (x := 0)).continuousWithinAt.eventually
      (show ∀ᶠ z in 𝓝 (t+(0:ℝ) • q), z ∈ F.foot K u by simpa using mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨r,⟨y,hy,he⟩,hr⟩ := (hq.and self_mem_nhdsWithin).exists
  change 0 < r at hr
  obtain ⟨x,hx,hx'⟩ := (show t ∈ F.foot K u from interior_subset ht)
  have hv : y-x ∈ V := AffineSubspace.vsub_mem_direction
    (subset_affineSpan _ _ hy) (subset_affineSpan _ _ hx)
  refine ⟨⟨r⁻¹ • (y-x),V.smul_mem _ hv⟩,?_⟩
  change F.index (r⁻¹ • (y-x)) = q
  rw [map_smul,map_sub,he,hx',add_sub_cancel_left,inv_smul_smul₀ hr.ne']

theorem direction_blend (K L : ConvexBody (E n)) (u : U n) (ha : a ∈ Ioo (0:ℝ) 1) :
    (affineSpan ℝ (exposed (K+L) u)).direction ≤
      (affineSpan ℝ (exposed (blend K L a) u)).direction := by
  obtain ⟨d,B,hd,he⟩ := blend_part K L ha
  obtain ⟨x,hx⟩ := (show (exposed B u).Nonempty from B.exists_mem_inner_eq_innerSupportFun u.val)
  rw [direction_affineSpan,vectorSpan,Submodule.span_le]
  rintro _ ⟨y,hy,z,hz,rfl⟩
  have h (v) (hv : v ∈ exposed (K+L) u) : d • v + x ∈ exposed (blend K L a) u := by
    rw [he,exposed_add,exposed_smul _ _ hd]
    exact ⟨_,⟨v,hv,rfl⟩,_,hx,rfl⟩
  have hh : d • y + x - (d • z + x) ∈ (affineSpan ℝ (exposed (blend K L a) u)).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan _ _ (h y hy)) (subset_affineSpan _ _ (h z hz))
  rw [add_sub_add_right_eq_sub,← smul_sub] at hh
  change y-z ∈ (affineSpan ℝ (exposed (blend K L a) u)).direction
  simpa only [inv_smul_smul₀ hd.ne'] using
    (affineSpan ℝ (exposed (blend K L a) u)).direction.smul_mem d⁻¹ hh

theorem Frame.fixed_factor (hi : InjOn F.index (exposed (K+L) u))
    (hf : (interior (F.foot (K+L) u)).Nonempty) (hu : 0 < ⟪u.val,F.axis.val⟫) :
    ∃ T : E n →ₗ[ℝ] E j, Function.Surjective T ∧
    ∀ {a : ℝ} {Y : ConvexBody (E n)} {s : ℝ} {x : E n}, a ∈ Ioo (0:ℝ) 1 → 0 < s →
      blend K L a = Y+s • unitBall n → Good (blend K L a) Y u x →
      ∀ {k : ℕ} (v : Blade n k), ⟪curvature Y k x v,v⟫ =
        ⟪exteriorPower.map k (F.sectionShape u (shape Y x)).toLinearMap
          (exteriorPower.map k T v),exteriorPower.map k T v⟫ := by
  have hv : (affineSpan ℝ (exposed (K+L) u)).direction ≤ LinearMap.ker (innerₗ _ u.val) := by
    rw [direction_affineSpan,vectorSpan,Submodule.span_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change ⟪u.val,x-y⟫ = 0
    rw [real_inner_comm,inner_sub_left,hx.2,hy.2,sub_self]
  obtain ⟨T,ht,hw⟩ := factor (F := F) (u := u)
    (fun _ hx => hv hx) (index_bijective hi hf) (F.direction_pos hu).1
  refine ⟨T,ht,?_⟩
  intro a Y s x ha hs he hg k v
  have hx : (u,x) ∈ bundle (blend K L a) := show x ∈ exposed _ _ from intrinsicInterior_subset hg.1
  have h₁ := (direction_blend K L u ha).trans (direction_ker hs he hx hg.2)
  have h₂ : shape Y x u.val = 0 := by
    rw [he] at hx
    rw [← gauss_eq hs hx,shape_normal (by rw [coreDist_eq hs.le hx]; exact hs) hg.2]
  have hp := hg.positive hs he
  have hh := hw (shape Y x) hp h₂ (fun _ h => h₁ h)
  let D := (F.sectionShape u (shape Y x)).toLinearMap
  exact Wedge.congruence T D (Wedge.polarized T D hp.isSymmetric
    (F.sectionShape_pos u hp).isSymmetric hh) v v

end Dar.Boundary.Chart
