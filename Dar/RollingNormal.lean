module

public import Dar.CouplingBundle
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

@[expose] public section

/-!
# Metric projection and the Gauss map of a parallel body

For a body Y and a positive radius s, the outward normal of Y + sB
at x is the projection residual divided by s. This formula gives a
globally Lipschitz extension of the Gauss map.
-/

open MeasureTheory Set ConvexBody
open scoped RealInnerProductSpace Pointwise NNReal

namespace Dar.Boundary
open Competitor

variable {n : ℕ} {Y : ConvexBody (E n)} {x : E n} {u : U n} {s : ℝ}

theorem interior_lt_h (hx : x ∈ interior (Y : Set (E n))) (u : U n) :
    ⟪x,u.val⟫ < h Y u := by
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hu := mem_sphere_zero_iff_norm.mp u.property
  have hy : x + (r/2) • u.val ∈ Y := by
    apply hm
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,
      Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  apply lt_of_lt_of_le _ (Y.inner_le_innerSupportFun u.val hy)
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
  linarith

theorem mem_bundle_iff : (u,x) ∈ bundle Y ↔ Y.IsOuterNormal x u.val := by
  constructor
  · rintro ⟨hx,he⟩
    change ⟪x,u.val⟫ = h Y u at he
    apply isOuterNormal_iff.mpr
    refine ⟨⟨subset_closure hx,fun hi => (interior_lt_h hi u).ne he⟩,
      mem_sphere_zero_iff_norm.mp u.property, ?_⟩
    intro y hy
    rw [real_inner_comm y u.val,real_inner_comm x u.val,he]
    exact Y.inner_le_innerSupportFun _ hy
  · intro h
    refine ⟨h.mem,le_antisymm (Y.inner_le_innerSupportFun _ h.mem) ?_⟩
    apply innerSupportFun_le_iff.mpr
    intro z hz
    change ⟪z,u.val⟫ ≤ ⟪x,u.val⟫
    rw [real_inner_comm u.val z,real_inner_comm u.val x]
    exact h.inner_le hz

/-- Nearest point in a compact convex body. -/
noncomputable def nearest (Y : ConvexBody (E n)) (x : E n) : E n :=
  (exists_norm_eq_iInf_of_complete_convex Y.nonempty Y.isCompact.isComplete Y.convex x).choose

theorem nearest_mem (Y : ConvexBody (E n)) (x : E n) : nearest Y x ∈ Y :=
  (exists_norm_eq_iInf_of_complete_convex Y.nonempty Y.isCompact.isComplete Y.convex x).choose_spec.1

theorem nearest_dist (Y : ConvexBody (E n)) (x : E n) :
    ‖x - nearest Y x‖ = ⨅ y : Y, ‖x - y.val‖ :=
  (exists_norm_eq_iInf_of_complete_convex Y.nonempty Y.isCompact.isComplete Y.convex x).choose_spec.2

theorem nearest_support (Y : ConvexBody (E n)) (x y : E n) (hy : y ∈ Y) :
    ⟪x-nearest Y x,y-nearest Y x⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero Y.convex (nearest_mem Y x)).mp
    (nearest_dist Y x) y hy

private theorem projection_bound (Y : ConvexBody (E n)) (x y : E n) :
    ‖nearest Y x - nearest Y y‖^2 ≤ ⟪x-y,nearest Y x - nearest Y y⟫ := by
  have h₁ := nearest_support Y x _ (nearest_mem Y y)
  have h₂ := nearest_support Y y _ (nearest_mem Y x)
  rw [←neg_sub (nearest Y x) (nearest Y y),inner_neg_right] at h₁
  rw [←real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_left]
  rw [inner_sub_left] at h₁ h₂
  linarith only [h₁,h₂]

theorem nearest_lipschitz (Y : ConvexBody (E n)) : LipschitzWith 1 (nearest Y) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  nlinarith only [(projection_bound Y x y).trans (real_inner_le_norm _ _),
    norm_nonneg (nearest Y x - nearest Y y), norm_nonneg (x-y)]

theorem residual_lipschitz (Y : ConvexBody (E n)) :
    LipschitzWith 1 (fun x => x - nearest Y x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, sub_sub_sub_comm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real]
  linarith only [projection_bound Y x y, sq_nonneg ‖nearest Y x - nearest Y y‖]

/-- The globally defined projection residual at the scale s. -/
noncomputable def rollingNormal (Y : ConvexBody (E n)) (s : ℝ) (x : E n) : E n :=
  s⁻¹ • (x - nearest Y x)

theorem rollingNormal_lipschitz (Y : ConvexBody (E n)) (s : ℝ) :
    LipschitzWith ‖s⁻¹‖₊ (rollingNormal Y s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [rollingNormal, rollingNormal, dist_eq_norm, ←smul_sub, norm_smul]
  have hl := (residual_lipschitz Y).dist_le_mul x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm] at hl
  exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)

theorem parallel_point (hs : 0 ≤ s) (hx : (u,x) ∈ bundle (Y + s • unitBall n)) :
    x = nearest Y x + s • u.val ∧ (u,nearest Y x) ∈ bundle Y := by
  have hu := mem_sphere_zero_iff_norm.mp u.property
  have hm : x ∈ (↑(Y + s • unitBall n) : Set (E n)) := hx.1
  rw [coe_add,coe_smul,coe_unitBall] at hm
  obtain ⟨y,hy,_,⟨v,hv,rfl⟩,he⟩ := hm
  change y + s • v = x at he
  rw [Metric.mem_closedBall,dist_zero_right] at hv
  have hn : ‖x - nearest Y x‖ ≤ s := by
    rw [nearest_dist]
    have hb : BddBelow (range (fun z : Y => ‖x - z.val‖)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨v,rfl⟩
      exact norm_nonneg _
    refine (ciInf_le hb (⟨y,hy⟩ : Y)).trans ?_
    change ‖x-y‖ ≤ _
    rw [←he,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs]
    exact mul_le_of_le_one_right hs hv
  have he' : ⟪x,u.val⟫ = (Y + s • unitBall n).innerSupportFun u.val := hx.2
  rw [innerSupportFun_add,innerSupportFun_smul hs,innerSupportFun_unitBall,hu,mul_one] at he'
  have hle : s ≤ ⟪x - nearest Y x,u.val⟫ := by
    rw [inner_sub_left,he']
    linarith only [Y.inner_le_innerSupportFun u.val (nearest_mem Y x)]
  have hv' : x - nearest Y x = s • u.val := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul s u.val,
      Real.norm_of_nonneg hs, hu, mul_one]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2, mul_le_mul_of_nonneg_left hle hs]
  have heq : x = nearest Y x + s • u.val := by rw [←hv']; abel
  refine ⟨heq,nearest_mem Y x,?_⟩
  change ⟪nearest Y x,u.val⟫ = Y.innerSupportFun u.val
  have hh := congrArg (fun z => ⟪z,u.val⟫) heq
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,he'] at hh
  linarith only [hh]

theorem rollingNormal_eq (hs : 0 < s) (hx : (u,x) ∈ bundle (Y + s • unitBall n)) :
    rollingNormal Y s x = u.val := by
  have he := (parallel_point hs.le hx).1
  rw [rollingNormal, show x - nearest Y x = s • u.val from sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _)),
    inv_smul_smul₀ hs.ne']

theorem parallel_bundle (hs : 0 ≤ s) (hx : (u,x) ∈ bundle Y) :
    (u, x+s • u.val) ∈ bundle (Y + s • unitBall n) := by
  have hu := mem_sphere_zero_iff_norm.mp u.property
  constructor
  · change x+s • u.val ∈ (↑(Y + s • unitBall n) : Set (E n))
    rw [coe_add,coe_smul,coe_unitBall]
    exact ⟨x,hx.1,_,⟨u.val,by rw [Metric.mem_closedBall,dist_zero_right,hu],rfl⟩,rfl⟩
  · change ⟪x+s • u.val,u.val⟫ = (Y + s • unitBall n).innerSupportFun u.val
    rw [innerSupportFun_add,innerSupportFun_smul hs,innerSupportFun_unitBall,
      inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
    rw [one_pow,mul_one]
    exact congrArg (fun z => z+s) hx.2

theorem parallel_normal_unique (hs : 0 < s) (hx : (u,x) ∈ bundle (Y + s • unitBall n))
    {v : U n} (hy : (v,x) ∈ bundle (Y + s • unitBall n)) : u = v :=
  Subtype.ext ((rollingNormal_eq hs hx).symm.trans (rollingNormal_eq hs hy))

theorem parallel_subset (Y : ConvexBody (E n)) (s : ℝ) : Y ≤ Y + s • unitBall n := by
  intro x hx
  change x ∈ (↑(Y + s • unitBall n) : Set (E n))
  rw [coe_add,coe_smul]
  exact ⟨x,hx,0,⟨0,interior_subset (zero_mem_interior_unitBall n),smul_zero _⟩,add_zero x⟩

variable [NeZero n]

/-- A positive ball summand gives a single outer normal everywhere. -/
theorem normal_eq_of_bundle {L : ConvexBody (E n)}
    (hL : (interior (L : Set (E n))).Nonempty)
    (hb : ∃ (s : ℝ) (Y : ConvexBody (E n)), 0 < s ∧ L = Y + s • unitBall n)
    (hx : (u,x) ∈ bundle L) : normal L x = u := by
  obtain ⟨s,Y,hs,rfl⟩ := hb
  exact parallel_normal_unique hs
    (mem_bundle_iff.mpr (normal_spec hL (mem_bundle_iff.mp hx).mem_frontier)) hx

theorem rollingNormal_on_frontier (hs : 0 < s)
    (hi : (interior (↑(Y + s • unitBall n) : Set (E n))).Nonempty)
    (hx : x ∈ frontier (↑(Y + s • unitBall n) : Set (E n))) :
    rollingNormal Y s x = (normal (Y + s • unitBall n) x).val :=
  rollingNormal_eq hs (mem_bundle_iff.mpr (normal_spec hi hx))

/-- Parallel displacement along the outer normal. -/
noncomputable def offset (Y : ConvexBody (E n)) (t : ℝ) (x : E n) : E n :=
  x + t • (normal Y x).val

theorem offset_lipschitz {L : ConvexBody (E n)}
    (hL : (interior (L : Set (E n))).Nonempty) (hs : 0 < s)
    (he : L = Y + s • unitBall n) (t : ℝ) :
    LipschitzOnWith (1 + ‖t‖₊ * ‖s⁻¹‖₊) (offset L t) (frontier (L : Set (E n))) := by
  subst L
  have hl : LipschitzWith (‖t‖₊ * ‖s⁻¹‖₊) (fun x => t • rollingNormal Y s x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← smul_sub, norm_smul, ←dist_eq_norm, NNReal.coe_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((rollingNormal_lipschitz Y s).dist_le_mul x y)
      (norm_nonneg _)
  intro x hx y hy
  simpa only [id_eq, offset, rollingNormal_on_frontier hs hL hx,
    rollingNormal_on_frontier hs hL hy] using (LipschitzWith.id.add hl) x y

end Dar.Boundary
