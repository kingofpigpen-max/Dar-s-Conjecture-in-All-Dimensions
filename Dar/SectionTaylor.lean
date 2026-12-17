module

public import Dar.SectionIdentity
public import Dar.RollingCost
public import Dar.TransverseExtend

@[expose] public section

/-!
# Taylor comparison with a third, fixed contact

The third contact need not be a point of differentiability. Its
velocity is zero. This permits comparison at arbitrary differentiated
parameters without first selecting a dense family closed under
convex combinations.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} {F : Frame n j} {u : U n}
  {K L M N A B C : ConvexBody (E n)} {s t d p q r : ℝ}
  {x y z e : E n} {W : E n →L[ℝ] E n}

def AtPoint (K : ConvexBody (E n)) (u : U n) (x : E n) (W : E n →L[ℝ] E n) : Prop :=
  ∃ (Y : ConvexBody (E n)) (s : ℝ), 0 < s ∧ K = Y + s • unitBall n ∧ Good K Y u x ∧ W = shape Y x

theorem AtPoint.positive (h : AtPoint K u x W) : W.IsPositive := by
  obtain ⟨Y,s,hs,hk,hg,rfl⟩ := h
  exact hg.positive hs hk

theorem AtPoint.arc (h : AtPoint K u x W) : ArcCost K u x W.toLinearMap := by
  obtain ⟨Y,s,hs,rfl,hg,rfl⟩ := h
  exact arcCost_shape hs (show x ∈ exposed _ _ from intrinsicInterior_subset hg.1) hg.2

theorem AtPoint.le {V : E n →L[ℝ] E n} (h : AtPoint K u x W) (h' : AtPoint K u x V) (v : E n) :
    ⟪W v,v⟫ ≤ ⟪V v,v⟫ := by
  obtain ⟨Y,s,hs,rfl,hg,rfl⟩ := h
  exact h'.arc.shape_le hs (show x ∈ exposed _ _ from intrinsicInterior_subset hg.1) hg.2 v

theorem AtPoint.unique {V : E n →L[ℝ] E n} (h : AtPoint K u x W) (h' : AtPoint K u x V) :
    W = V := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  exact Wedge.polarized (LinearMap.id : E n →ₗ[ℝ] E n) V.toLinearMap h.positive.isSymmetric
    h'.positive.isSymmetric (fun v => le_antisymm (h.le h' v) (h'.le h v)) v

theorem AtPoint.test (h : AtPoint K u x W) {v : E n} (hv : ⟪u.val,v⟫ = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), testArc x v u (⟪W v,v⟫+δ) τ ∈ K := by
  obtain ⟨Y,s,hs,rfl,hg,rfl⟩ := h
  exact testArc_mem hs (show x ∈ exposed _ _ from intrinsicInterior_subset hg.1) hg.2 hv hδ

theorem AtPoint.bound (h : AtPoint K u x W) {v : E n} (hv : ⟪u.val,v⟫ = 0)
    {c : ℝ} (hc : ∀ᶠ τ in 𝓝 (0 : ℝ), testArc x v u c τ ∈ K) :
    ⟪W v,v⟫ ≤ c := by
  obtain ⟨Y,s,hs,rfl,hg,rfl⟩ := h
  exact shape_le_of_testArc hs (show x ∈ exposed _ _ from intrinsicInterior_subset hg.1) hg.2 hv hc

theorem three_cost {R S : E n →L[ℝ] E n} (hx : AtPoint K u x R) (hy : AtPoint L u y S)
    (hz : AtPoint M u z W) (he : e ∈ N) (hp : 0 < p) (hq : 0 < q) (r : ℝ)
    (hM : M = p • K + q • L + r • N) (hZ : z = p • x + q • y + r • e)
    {v w : E n} (hv : ⟪u.val,v⟫ = 0) (hw : ⟪u.val,w⟫ = 0) :
    ⟪W (p • v + q • w),p • v + q • w⟫ ≤ p*⟪R v,v⟫ + q*⟪S w,w⟫ := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ / (p+q)
  have hε : 0 < ε := div_pos hδ (add_pos hp hq)
  have h : p*⟪R v,v⟫ + q*⟪S w,w⟫ + δ = p*(⟪R v,v⟫ + ε) + q*(⟪S w,w⟫ + ε) := by
    have hh : ε * (p+q) = δ := div_mul_cancel₀ δ (add_pos hp hq).ne'
    rw [← hh]
    ring
  apply hz.bound
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hv,hw,mul_zero,mul_zero,add_zero]
  filter_upwards [hx.test hv hε,hy.test hw hε] with τ hx' hy'
  rw [hM,hZ,h]
  change _ ∈ (↑(p • K + q • L + r • N) : Set (E n))
  rw [coe_add,coe_add,coe_smul,coe_smul,coe_smul]
  refine ⟨_,⟨_,⟨_,hx',rfl⟩,_,⟨_,hy',rfl⟩,rfl⟩,_,⟨_,he,rfl⟩,?_⟩
  unfold testArc
  module

theorem Frame.tangentLift_orth (F : Frame n j) (u : U n) (v : E j) :
    ⟪u.val,F.tangentLift u v⟫ = 0 := by
  change ⟪u.val,F.lift (Ellipsoid.unitDeriv (F.direction u).val v)⟫ = 0
  rw [← F.part_inner]
  nth_rw 1 [← F.recover u]
  rw [real_inner_smul_left,Ellipsoid.unitDeriv_inner (ne_zero_of_mem_unit_sphere _),mul_zero]

theorem three_section {R S : E n →L[ℝ] E n} (hx : AtPoint K u x R) (hy : AtPoint L u y S)
    (hz : AtPoint M u z W) (he : e ∈ N) (hp : 0 < p) (hq : 0 < q) (r : ℝ)
    (hM : M = p • K + q • L + r • N) (hZ : z = p • x + q • y + r • e)
    (F : Frame n j) (v w : E j) :
    ⟪F.sectionShape u W (p • v+q • w),p • v+q • w⟫ ≤
      p*⟪F.sectionShape u R v,v⟫ + q*⟪F.sectionShape u S w,w⟫ := by
  have h := three_cost hx hy hz he hp hq r hM hZ
    (F.tangentLift_orth u v) (F.tangentLift_orth u w)
  rw [F.sectionShape_inner,F.sectionShape_inner,F.sectionShape_inner,
    map_add,map_smul,map_smul]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖F.part u.val‖⁻¹)).trans_eq
  ring

end Dar.Boundary.Chart
