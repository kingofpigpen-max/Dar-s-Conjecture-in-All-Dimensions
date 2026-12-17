module

public import Dar.GibbsCompact
public import Dar.GibbsUniform
public import Dar.GaugePotential

@[expose] public section

/-!
# Families of uniformly rounded bodies

A fixed inner ball controls the gauge under perturbation in Hausdorff
distance. The graph of the gradient of the potential is closed by its
supporting inequalities. Local boundedness then gives continuity with
respect to the body, even at the limiting nonsmooth support function.
-/

open Module Set Filter Topology MeasureTheory Metric ConvexBody InnerProductSpace
open scoped RealInnerProductSpace NNReal Pointwise

namespace Dar.Boundary.Smoothing
open Competitor

variable {n : ℕ} [NeZero n] {I : Type} [TopologicalSpace I]
    {K : I → ConvexBody (E n)} {r R : ℝ}

structure Family (K : I → ConvexBody (E n)) (r R : ℝ) : Prop where
  small : 0 < r
  large : 0 < R
  continuous : Continuous K
  inside : ∀ i, Metric.closedBall (0:E n) r ⊆ (K i : Set (E n))
  outside : ∀ i, (K i : Set (E n)) ⊆ Metric.closedBall 0 R
  rounded : ∀ i, ∃ Y, K i = Y + r • unitBall n

omit [NeZero n] in
theorem radius_ball (hr : 0 < r) : (↑(r • unitBall n) : Set (E n)) = Metric.closedBall 0 r := by
  rw [coe_smul,coe_unitBall,_root_.smul_closedBall' hr.ne',smul_zero,Real.norm_of_nonneg hr.le,mul_one]

omit [NeZero n] in
theorem radius_support (hr : 0 < r) (u : U n) :
    (r • unitBall n).innerSupportFun u.val = r := by
  rw [innerSupportFun_smul hr.le,innerSupportFun_unitBall,norm_eq_of_mem_sphere u,mul_one]

namespace Family
variable (P : Family K r R)
include P

omit [NeZero n] in
theorem ball (i : I) : Metric.ball (0:E n) r ⊆ (K i : Set (E n)) :=
  ball_subset_closedBall.trans (P.inside i)

omit [NeZero n] in
theorem origin (i : I) : (0:E n) ∈ interior (K i : Set (E n)) :=
  mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ P.small) (P.ball i))

omit [NeZero n] in
theorem small_support (i : I) (u : U n) : r ≤ (K i).innerSupportFun u.val := by
  have h : r • unitBall n ≤ K i :=
    SetLike.coe_subset_coe.mp ((radius_ball P.small).subset.trans (P.inside i))
  exact (radius_support P.small u).symm.trans_le (le_iff_forall_innerSupportFun_sphere_le.mp h u)

omit [NeZero n] in
theorem large_support (i : I) (u : U n) : (K i).innerSupportFun u.val ≤ R := by
  have h : K i ≤ R • unitBall n :=
    SetLike.coe_subset_coe.mp ((P.outside i).trans (radius_ball P.large).symm.subset)
  exact (le_iff_forall_innerSupportFun_sphere_le.mp h u).trans_eq (radius_support P.large u)

omit [NeZero n] in
private theorem gauge_bound (i j : I) (x : E n) :
    gauge (K j : Set (E n)) x ≤ (1+dist (K i) (K j)/r) * gauge (K i : Set (E n)) x := by
  have hr := P.small
  let c := 1+dist (K i) (K j)/r
  have hc : 0 < c := by unfold c; positivity
  have h : K i ≤ c • K j := by
    apply le_iff_forall_innerSupportFun_sphere_le.mpr
    intro u
    rw [innerSupportFun_smul hc.le]
    have hl := (abs_le.mp (abs_innerSupportFun_sphere_sub_le_dist (K i) (K j) u)).2
    have ht := mul_le_mul_of_nonneg_left (P.small_support j u)
      (div_nonneg (dist_nonneg (x:=K i) (y:=K j)) hr.le)
    rw [div_mul_cancel₀ _ hr.ne'] at ht
    unfold c
    linarith
  have hm := gauge_mono (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp (P.origin i)))
    (SetLike.coe_subset_coe.mpr h) x
  rw [coe_smul,gauge_smul_left_of_nonneg hc.le,Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,
    div_le_iff₀ hc,mul_comm] at hm
  exact hm

omit [NeZero n] in
theorem vary (x : E n) : Continuous (fun i => gauge (K i : Set (E n)) x) := by
  apply continuous_iff_continuousAt.mpr
  intro i
  have hd := ((P.continuous.tendsto i).dist (tendsto_const_nhds (x:=K i))).div_const r
  simp only [dist_self,zero_div] at hd
  have hu := (tendsto_const_nhds (x:=(1:ℝ))).add hd
  simp only [add_zero] at hu
  have hu' := hu.mul_const (gauge (K i : Set (E n)) x)
  have hl := (tendsto_const_nhds (x:=gauge (K i : Set (E n)) x)).div hu one_ne_zero
  rw [one_mul] at hu'
  rw [div_one] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu'
  · intro j
    have hr := P.small
    simp only [Pi.div_apply]
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact P.gauge_bound j i x
  · intro j
    simp only [dist_comm (K j) (K i)]
    exact P.gauge_bound i j x

theorem potential (i : I) : Gibbs.Potential (Boundary.potential (K i)) := by
  obtain ⟨Y,hY⟩ := P.rounded i
  obtain ⟨c,C,hc,-,h⟩ := potential_bounds (P.origin i)
  exact ⟨potential_convex (P.origin i),potential_diff (P.origin i) P.small hY,
    potential_lipschitz (P.origin i) P.small hY,⟨c,hc,fun x => (h x).1⟩⟩

theorem parameter :
    Gibbs.Parameter (fun i => Boundary.potential (K i)) (R⁻¹^2/2) :=
  ⟨by have := P.large; positivity,fun i x =>
      (potential_bounds_ball P.small P.large (P.ball i) (P.outside i) x).1,
    fun i => (P.potential i).diff.continuous,fun x => ((P.vary x).pow 2).div_const 2⟩

theorem lipschitz :
    ∃ L, ∀ i, LipschitzWith L (gradient (Boundary.potential (K i))) := by
  obtain ⟨L,hL⟩ := potential_lipschitz_ball n P.small P.large P.small
  refine ⟨L,fun i => ?_⟩
  obtain ⟨Y,hY⟩ := P.rounded i
  exact hL _ _ (P.ball i) (P.outside i) hY

omit [NeZero n] P in
theorem potential_zero (K : ConvexBody (E n)) : Boundary.potential K 0 = 0 := by
  simp [Boundary.potential]

omit [NeZero n] P in
theorem gradient_zero (K : ConvexBody (E n)) : gradient (Boundary.potential K) 0 = 0 := by
  have h : IsLocalMin (Boundary.potential K) 0 := Eventually.of_forall fun x =>
    (potential_zero K).trans_le (div_nonneg (sq_nonneg _) (by norm_num))
  rw [gradient,h.fderiv_eq_zero,map_zero]

omit [NeZero n] P in
private theorem gradient_unique {F : E n → ℝ} (H : Gibbs.Potential F) (x u : E n) :
    gradient F x = u ↔ ∀ z, F x-⟪u,x⟫ ≤ F z-⟪u,z⟫ := by
  constructor
  · rintro rfl
    exact H.minimizes x
  intro h
  have hm : IsLocalMin (fun y => F y-⟪u,y⟫) x := Eventually.of_forall h
  have hd := hm.hasFDerivAt_eq_zero ((H.diff x).hasFDerivAt.sub (innerSL ℝ u).hasFDerivAt)
  rw [gradient,sub_eq_zero.mp hd]
  exact (toDual ℝ (E n)).symm_apply_apply u

theorem gradient_continuous :
    Continuous (fun p : I × E n => gradient (Boundary.potential (K p.1)) p.2) := by
  obtain ⟨L,hL⟩ := P.lipschitz
  apply continuous_prod_of_continuous_lipschitzWith' _ L hL
  intro x
  let S := Metric.closedBall (0:E n) (L * ‖x‖)
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f : I → S := fun i => ⟨gradient (Boundary.potential (K i)) x,by
    have h := (hL i).dist_le_mul x 0
    rw [gradient_zero,dist_zero_right,dist_zero_right] at h
    exact mem_closedBall_zero_iff.mpr h⟩
  have hf : Continuous f := by
    apply continuous_of_isClosed_graph
    have he : f.graph = ⋂ z : E n,
        {p : I × S | Boundary.potential (K p.1) x-⟪p.2.val,x⟫ ≤
          Boundary.potential (K p.1) z-⟪p.2.val,z⟫} := by
      ext ⟨i,u⟩
      rw [Function.mem_graph,Subtype.ext_iff,mem_iInter]
      exact gradient_unique (P.potential i) x u.val
    rw [he]
    refine isClosed_iInter fun z => isClosed_le ?_ ?_
    · exact ((P.parameter.vary x).comp continuous_fst).sub
        ((continuous_subtype_val.comp continuous_snd).inner continuous_const)
    · exact ((P.parameter.vary z).comp continuous_fst).sub
        ((continuous_subtype_val.comp continuous_snd).inner continuous_const)
  exact continuous_subtype_val.comp hf

end Family
end Dar.Boundary.Smoothing
