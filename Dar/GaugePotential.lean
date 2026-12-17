module

public import Dar.ConeChange
public import Dar.RollingGauss

@[expose] public section

/-!
# The square of the Minkowski functional

For a parallel body containing the origin in its interior, the gradient
of half the square of the gauge is homogeneous of degree one. Its values
on the boundary are the supporting covectors normalized by the support
height. This gives a global Lipschitz estimate, including at the origin.
-/

open Set ConvexBody Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal

namespace Dar.Boundary
open Competitor

variable {n : ℕ} {K Y : ConvexBody (E n)} {a x : E n} {s r : ℝ}

noncomputable def potential (K : ConvexBody (E n)) (a : E n) : ℝ :=
  gauge (K : Set (E n)) a ^ 2 / 2

theorem potential_convex (hi : (0 : E n) ∈ interior (K : Set (E n))) :
    ConvexOn ℝ univ (potential K) := by
  have hg : ConvexOn ℝ univ (gauge (K : Set (E n))) := by
    refine ⟨convex_univ,fun a _ b _ c d hc hd _ => ?_⟩
    refine (gauge_add_le K.convex (absorbent_nhds_zero
      (mem_interior_iff_mem_nhds.mp hi)) _ _).trans ?_
    rw [gauge_smul_of_nonneg hc,gauge_smul_of_nonneg hd]
  unfold potential
  simpa only [Pi.pow_apply,div_eq_inv_mul,smul_eq_mul] using
    (hg.pow (fun _ _ => gauge_nonneg _) 2).smul (show (0:ℝ) ≤ 2⁻¹ by norm_num)

theorem potential_bounds_ball {R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h₁ : ball (0 : E n) r ⊆ (K : Set (E n)))
    (h₂ : (K : Set (E n)) ⊆ Metric.closedBall 0 R) (x : E n) :
    R⁻¹^2/2 * ‖x‖^2 ≤ potential K x ∧ potential K x ≤ r⁻¹^2/2 * ‖x‖^2 := by
  have ha : ‖x‖ / R ≤ gauge (K : Set (E n)) x :=
    le_gauge_of_subset_closedBall (absorbent_nhds_zero
      (mem_of_superset (ball_mem_nhds _ hr) h₁)) hR.le h₂
  have hb : gauge (K : Set (E n)) x ≤ ‖x‖ / r :=
    (le_div_iff₀ hr).mpr ((mul_comm _ _).trans_le (mul_gauge_le_norm h₁))
  unfold potential
  constructor
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ha 2) (by norm_num : (0:ℝ) ≤ 2))
    rw [div_eq_mul_inv ‖x‖]; ring
  · refine le_trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (gauge_nonneg _) hb 2) (by norm_num : (0:ℝ) ≤ 2)) (le_of_eq ?_)
    rw [div_eq_mul_inv ‖x‖]; ring

theorem potential_bounds (hi : (0 : E n) ∈ interior (K : Set (E n))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x, c * ‖x‖^2 ≤ potential K x ∧
      potential K x ≤ C * ‖x‖^2 := by
  have hh := mem_interior_iff_mem_nhds.mp hi
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hh
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall (0 : E n)).mp K.isCompact.isBounded
  have hp : 0 < |R|+1 := by positivity
  refine ⟨(|R|+1)⁻¹^2/2,r⁻¹^2/2,by positivity,by positivity,fun x => ?_⟩
  exact potential_bounds_ball hr hp hb
    (hR.trans (closedBall_subset_closedBall (by linarith [le_abs_self R]))) x

private theorem potential_zero (hi : (0 : E n) ∈ interior (K : Set (E n))) :
    HasGradientAt (potential K) 0 0 := by
  obtain ⟨_,C,_,hp,hC⟩ := potential_bounds hi
  rw [hasGradientAt_iff_hasFDerivAt,map_zero]
  apply hasFDerivAt_iff_isLittleO.mpr
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [ball_mem_nhds (0:E n) (div_pos hε hp)] with y hy
  rw [mem_ball,dist_zero_right,lt_div_iff₀ hp] at hy
  have h₀ : potential K 0 = 0 := by simp [potential]
  have hy' : 0 ≤ potential K y := by unfold potential; positivity
  simp only [_root_.zero_apply,h₀,sub_zero,Real.norm_of_nonneg hy']
  exact (hC y).2.trans (by nlinarith [mul_le_mul_of_nonneg_right hy.le (norm_nonneg y)])

/-- The unit normal divided by the support height, extended off the
boundary using the Gauss map of the outer parallel surfaces of Y. -/
noncomputable def supportGradient (Y : ConvexBody (E n)) (x : E n) : E n :=
  ⟪gauss Y x,x⟫⁻¹ • gauss Y x

variable [NeZero n]

theorem frontier_gauss (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (hx : x ∈ frontier (K : Set (E n))) :
    gauss Y x = (normal K x).val :=
  gauss_eq hs (he ▸ mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx))

theorem hasGradientAt_potential (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (a : E n) :
    HasGradientAt (potential K) (coneLift K (supportGradient Y) a) a := by
  by_cases ha : a = 0
  · subst a
    simpa [coneLift] using potential_zero hi
  have hg := hasFDerivAt_gauge_parallel hi hs he ha
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hg.mul hg).mul_const (2:ℝ)⁻¹ using 1
  · ext x
    simp only [potential,Pi.mul_apply,pow_two,div_eq_mul_inv]
  · ext x
    rw [coneLift,supportGradient,frontier_gauss hi hs he (radial_mem_frontier hi ha),
      InnerProductSpace.toDual_apply_apply,real_inner_smul_left,real_inner_smul_left]
    simp only [coneCovector,_root_.smul_apply,_root_.add_apply,
      smul_eq_mul,innerSL_apply_apply]
    ring

theorem potential_diff (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) : Differentiable ℝ (potential K) :=
  fun a => (hasGradientAt_potential hi hs he a).differentiableAt

theorem gradient_potential (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) :
    gradient (potential K) = coneLift K (supportGradient Y) :=
  gradient_eq (hasGradientAt_potential hi hs he)

theorem gradient_ray (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hx : x ∈ frontier (K : Set (E n))) (hr : 0 < r) :
    gradient (potential K) (r • x) =
      (r / ⟪(normal K x).val,x⟫) • (normal K x).val := by
  rw [gradient_potential hi hs he,coneLift,radial_smul K x hr,radial_fixed hi hx,
    gauge_smul_of_nonneg hr.le,
    (gauge_eq_one_iff_mem_frontier K.convex (mem_interior_iff_mem_nhds.mp hi)).mpr hx,
    supportGradient,frontier_gauss hi hs he hx,smul_eq_mul,mul_one,smul_smul,div_eq_mul_inv]

theorem frontier_support_lower (hr : 0 < r) (h₁ : ball (0 : E n) r ⊆ (K : Set (E n)))
    (hx : x ∈ frontier (K : Set (E n))) : r ≤ ⟪(normal K x).val,x⟫ := by
  have hu := (normal K x).property
  have hi := mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ hr) h₁)
  have hb : Metric.closedBall (0 : E n) r ⊆ (K : Set (E n)) := by
    rw [← closure_ball _ hr.ne']
    exact closure_minimal h₁ K.isClosed
  have hz : r • (normal K x).val ∈ K := by
    apply hb
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le,
      mem_sphere_zero_iff_norm.mp hu,mul_one]
  have ht := (normal_spec ⟨0,hi⟩ hx).inner_le hz
  rwa [real_inner_smul_right,real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp hu,one_pow,mul_one] at ht

private theorem supportGradient_uniform (n : ℕ) [NeZero n] {R : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ c, ∀ (K Y : ConvexBody (E n)), ball (0 : E n) r ⊆ (K : Set (E n)) →
      (K : Set (E n)) ⊆ Metric.closedBall 0 R → K = Y+s • unitBall n →
      LipschitzOnWith c (supportGradient Y) (frontier (K : Set (E n))) := by
  let g := fun p : E n × E n => ⟪p.1,p.2⟫⁻¹ • p.1
  let D := (sphere (0 : E n) 1 ×ˢ Metric.closedBall (0 : E n) R) ∩ {p | r ≤ ⟪p.1,p.2⟫}
  have hc : IsCompact D := ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const (continuous_fst.inner continuous_snd))
  have hl : LocallyLipschitzOn D g := by
    intro p hp'
    have hp : ⟪p.1,p.2⟫ ≠ 0 := (hr.trans_le hp'.2).ne'
    have hd : ContDiffAt ℝ 1 g p :=
      ((contDiffAt_fst.inner ℝ contDiffAt_snd).inv hp).smul contDiffAt_fst
    obtain ⟨C,t,ht,hC⟩ := hd.exists_lipschitzOnWith
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,hC⟩
  obtain ⟨c,hc'⟩ := hl.exists_lipschitzOnWith_of_compact hc
  refine ⟨c * max ‖s⁻¹‖₊ 1,fun K Y h₁ h₂ he => ?_⟩
  let f := fun x : E n => (rollingNormal Y s x,x)
  have hi := mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ hr) h₁)
  have hf := (rollingNormal_lipschitz Y s).prodMk LipschitzWith.id
  have hfg (x : E n) (hx : x ∈ frontier (K : Set (E n))) :
      (f x).1 = (normal K x).val :=
    rollingNormal_eq hs (he ▸ mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx))
  have hm : MapsTo f (frontier (K : Set (E n))) D := by
    intro x hx
    refine ⟨⟨?_,h₂ (K.isClosed.frontier_subset hx)⟩,?_⟩
    · rw [hfg x hx]
      exact (normal K x).property
    · change r ≤ ⟪(f x).1,x⟫
      rw [hfg x hx]
      exact frontier_support_lower hr h₁ hx
  have hh := hc'.comp hf.lipschitzOnWith hm
  have heq (x : E n) (hx : x ∈ frontier (K : Set (E n))) :
      supportGradient Y x = (g ∘ f) x := by
    rw [Function.comp_apply,supportGradient,frontier_gauss hi hs he hx,← hfg x hx]
  intro a ha b hb
  rw [heq a ha,heq b hb]
  exact hh ha hb

omit [NeZero n] in
theorem coneLift_global {F : E n → E n} {c d : ℝ≥0} {R S : ℝ}
    (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hf : LipschitzOnWith c F (frontier (K : Set (E n))))
    (hR : ∀ x ∈ (K : Set (E n)), ‖x‖ ≤ R)
    (hS : ∀ x ∈ frontier (K : Set (E n)), ‖F x‖ ≤ S)
    (hd : LipschitzWith d (gauge (K : Set (E n)))) :
    LipschitzWith (c * (1 + d * ‖R‖₊) + d * ‖S‖₊) (coneLift K F) := by
  let q := gauge (K : Set (E n))
  let C := c * (1 + d * ‖R‖₊) + d * ‖S‖₊
  have hz (a : E n) : dist (coneLift K F a) (coneLift K F 0) ≤ C * dist a 0 := by
    by_cases ha : a = 0
    · simp [ha]
    have hb := hd.dist_le_mul a 0
    rw [gauge_zero,dist_zero_right] at hb
    rw [coneLift,coneLift,gauge_zero,zero_smul,dist_zero_right,norm_smul]
    refine (mul_le_mul hb ((hS _ (radial_mem_frontier hi ha)).trans
      (Real.le_norm_self S)) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ ↑(c * (1 + d * ‖R‖₊)))) (dist_nonneg)
  apply LipschitzWith.of_dist_le_mul
  change ∀ a b, dist (coneLift K F a) (coneLift K F b) ≤ C * dist a b
  intro a b
  by_cases ha : a = 0
  · rw [ha,dist_comm,dist_comm (0:E n)]
    exact hz b
  by_cases hb : b = 0
  · rw [hb]
    exact hz a
  have ha' := radial_mem_frontier hi ha
  have hb' := radial_mem_frontier hi hb
  have hr := (hR _ (K.isClosed.frontier_subset hb')).trans (Real.le_norm_self R)
  have hs := (hS _ hb').trans (Real.le_norm_self S)
  have hq : ‖q a-q b‖ ≤ d * dist a b := by rw [←dist_eq_norm]; exact hd.dist_le_mul a b
  have hqa : 0 ≤ q a := gauge_nonneg _
  have h₁ : q a * dist (radial K a) (radial K b) ≤ (1+d*‖R‖) * dist a b := by
    rw [dist_eq_norm,←Real.norm_of_nonneg hqa,←norm_smul,
      smul_sub,show q a • radial K a = a from gauge_radial hi ha,add_mul,one_mul]
    have he : a - q a • radial K b = (a-b) - (q a-q b) • radial K b := by
      rw [sub_smul,show q b • radial K b = b from gauge_radial hi hb]; abel
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq (dist_eq_norm a b).symm) ?_)
    rw [norm_smul,mul_right_comm (d : ℝ)]
    exact mul_le_mul hq hr (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (hf.dist_le_mul _ ha' _ hb') hqa
  change dist (q a • F (radial K a)) (q b • F (radial K b)) ≤ _
  unfold C
  rw [dist_eq_norm,← sub_add_sub_cancel _
    (q a • F (radial K b)),←smul_sub,←sub_smul,NNReal.coe_add,NNReal.coe_mul,
    NNReal.coe_add,NNReal.coe_one,NNReal.coe_mul,NNReal.coe_mul,coe_nnNorm,
    coe_nnNorm,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg hqa,←dist_eq_norm]
    refine h₂.trans ?_
    rw [mul_left_comm,mul_assoc (c : ℝ)]
    exact mul_le_mul_of_nonneg_left h₁ c.coe_nonneg
  · rw [norm_smul,mul_right_comm (d : ℝ)]
    exact mul_le_mul hq hs (norm_nonneg _) (by positivity)

theorem potential_lipschitz_ball (n : ℕ) [NeZero n] {R : ℝ} (hr : 0 < r)
    (_hR : 0 < R) (hs : 0 < s) :
    ∃ c, ∀ (K Y : ConvexBody (E n)), ball (0 : E n) r ⊆ (K : Set (E n)) →
      (K : Set (E n)) ⊆ Metric.closedBall 0 R → K = Y+s • unitBall n →
      LipschitzWith c (gradient (potential K)) := by
  obtain ⟨c,hc⟩ := supportGradient_uniform n (R := R) hr hs
  let d : ℝ≥0 := (⟨r,hr.le⟩ : ℝ≥0)⁻¹
  refine ⟨c * (1+d * ‖R‖₊) + d * ‖r⁻¹‖₊,fun K Y h₁ h₂ he => ?_⟩
  have hi := mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ hr) h₁)
  rw [gradient_potential hi hs he]
  apply coneLift_global hi (hc K Y h₁ h₂ he) _ _ (K.convex.lipschitzWith_gauge
    (r := ⟨r,hr.le⟩) hr h₁)
  · intro x hx
    simpa [Metric.mem_closedBall] using h₂ hx
  · intro x hx
    have hu := (normal K x).property
    have ht := frontier_support_lower hr h₁ hx
    rw [supportGradient,frontier_gauss hi hs he hx,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hr.le.trans ht)),mem_sphere_zero_iff_norm.mp hu,mul_one]
    exact (inv_le_inv₀ (hr.trans_le ht) hr).mpr ht

theorem potential_lipschitz (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) :
    ∃ c, LipschitzWith c (gradient (potential K)) := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall (0 : E n)).mp K.isCompact.isBounded
  obtain ⟨c,hc⟩ := potential_lipschitz_ball n hr (by positivity : 0 < |R|+1) hs
  exact ⟨c,hc K Y hb (hR.trans (closedBall_subset_closedBall (by linarith [le_abs_self R]))) he⟩

end Dar.Boundary
