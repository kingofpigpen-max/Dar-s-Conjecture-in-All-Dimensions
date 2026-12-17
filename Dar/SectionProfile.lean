module

public import Dar.SectionRound
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-!
# Horizontal bounds at strict contact

Subtract a supporting plane and place the contact at the origin.
Differentiability of the gradient there controls the two radii of the
horizontal slice. The lower estimate tests the support at the midpoint.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal

namespace Dar.Sections

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D : Set X} {f : X → ℝ} {G : X → X}

structure Profile (D : Set X) (f : X → ℝ) (G : X → X) : Prop where
  compact : IsCompact D
  convex : ConvexOn ℝ D f
  lower : LowerSemicontinuousOn f D
  zero : f 0 = 0
  stationary : G 0 = 0
  strict : ∀ v ≠ (0:X), v ∈ D → 0 < f v
  regular : ∃ r : ℝ, 0 < r ∧ closedBall 0 r ⊆ D ∧
    (∀ x ∈ closedBall 0 r, HasGradientAt f (G x) x) ∧
    ∃ M : ℝ≥0, LipschitzOnWith M G (closedBall 0 r)
  diff : DifferentiableAt ℝ G 0

theorem support {x y g : X} (hf : ConvexOn ℝ D f) (hx : x ∈ D) (hy : y ∈ D)
    (hg : HasGradientAt f g x) : f x + ⟪g,y-x⟫ ≤ f y := by
  let p := fun t : ℝ => x + t • (y-x)
  have hp : HasDerivAt p (y-x) 0 := by
    simpa only [p,one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (y-x)).const_add x)
  have hd : HasDerivAt (f ∘ p) ⟪g,y-x⟫ 0 := by
    have he : HasGradientAt f g (p 0) := by simpa [p] using hg
    exact he.hasFDerivAt.comp_hasDerivAt _ hp
  rw [← le_sub_iff_add_le']
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope_left_right.mp hd).2)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with t h₀ h₁
  have ht : 0 < t := h₀
  have ht' : t < 1 := h₁
  have h := hf.2 hx hy (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel _ _)
  rw [show (1-t) • x + t • y = p t by unfold p; module,smul_eq_mul,smul_eq_mul] at h
  rw [slope_def_field,Function.comp_apply,Function.comp_apply,show p 0 = x by simp [p],
    sub_zero,div_le_iff₀ ht]
  linarith only [h]

namespace Profile

variable (p : Profile D f G)
include p

theorem inside : (0:X) ∈ interior D := by
  obtain ⟨r,hr,hr',_⟩ := p.regular
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (closedBall_mem_nhds _ hr) hr')

theorem nonneg {v : X} (hv : v ∈ D) : 0 ≤ f v := by
  by_cases he : v = 0
  · rw [he,p.zero]
  exact (p.strict v he hv).le

theorem shrink (W : Set X) (hw : W ∈ 𝓝 (0:X)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Q D f 0 h ⊆ W := by
  apply shrink_Q p.compact p.lower _ W hw
  intro v hv h₁ h₂
  rw [zero_add] at h₁ ⊢
  rw [p.zero,mul_zero]
  exact add_pos_of_pos_of_nonneg (p.strict v hv h₁) (p.nonneg h₂)

theorem local_support :
    ∀ᶠ x in 𝓝 (0:X), x ∈ D ∧ ∀ y ∈ D, f x + ⟪G x,y-x⟫ ≤ f y := by
  obtain ⟨r,hr,hr',hgrad,_⟩ := p.regular
  filter_upwards [closedBall_mem_nhds (0:X) hr] with x hx
  exact ⟨hr' hx,fun _ hy => support p.convex (hr' hx) hy (hgrad x hx)⟩

theorem upper : ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in 𝓝 (0:X), x ∈ D ∧ f x ≤ M * ‖x‖^2 := by
  obtain ⟨r,hr,_,_,M,hM⟩ := p.regular
  refine ⟨M+1,by positivity,?_⟩
  filter_upwards [closedBall_mem_nhds (0:X) hr,p.local_support] with x hx hs
  refine ⟨hs.1,?_⟩
  have hg := hM.dist_le_mul x hx 0 (mem_closedBall_self hr.le)
  rw [p.stationary,dist_zero_right,dist_zero_right] at hg
  have he := hs.2 0 (interior_subset p.inside)
  rw [p.zero,zero_sub,inner_neg_right] at he
  nlinarith only [he,real_inner_le_norm (G x) x,mul_le_mul_of_nonneg_right hg (norm_nonneg x),
    sq_nonneg ‖x‖]

theorem lower_horizontal (E : Submodule ℝ X)
    (hp : ∀ y ∈ E, y ≠ (0:X) → 0 < ⟪fderiv ℝ G 0 y,y⟫) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ x in 𝓝 (0:X), x ∈ E → m * ‖x‖^2 ≤ f x := by
  let H := fderiv ℝ G 0
  have hK : IsCompact ((E : Set X) ∩ sphere (0:X) 1) :=
    (isCompact_sphere _ _).inter_left E.isClosed_of_finiteDimensional
  obtain ⟨b,hb,hb'⟩ := hK.exists_forall_le'
    (show Continuous (fun x => ⟪H x,x⟫) by fun_prop).continuousOn
    (a := 0) (fun x hx => hp _ hx.1 (by
      intro he; have := mem_sphere_zero_iff_norm.mp hx.2; simp [he] at this))
  have hB (x : X) (hx : x ∈ E) : b * ‖x‖^2 ≤ ⟪H x,x⟫ := by
    by_cases he : x = 0
    · simp [he]
    have hn := norm_pos_iff.mpr he
    have hi : ‖x‖⁻¹ • x ∈ sphere (0:X) 1 :=
      mem_sphere_zero_iff_norm.mpr (by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne'])
    have h := hb' _ ⟨E.smul_mem _ hx,hi⟩
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,
      le_inv_mul_iff₀ hn,le_inv_mul_iff₀ hn] at h
    linarith only [h]
  have he : ∀ᶠ x in 𝓝 (0:X), ‖G x - H x‖ ≤ b/2 * ‖x‖ := by
    simpa only [p.stationary,sub_zero] using p.diff.hasFDerivAt.isLittleO.bound (half_pos hb)
  have ht : Tendsto (fun x : X => (1/2:ℝ) • x) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : X => x) (𝓝 0) (𝓝 0) from tendsto_id).const_smul (1/2:ℝ)
  refine ⟨b/8,by positivity,?_⟩
  filter_upwards [ht.eventually he,ht.eventually p.local_support,mem_interior_iff_mem_nhds.mp p.inside]
    with x hx h₁ h₂ hE
  let y := (1/2:ℝ) • x
  have hh := h₁.2 x h₂
  rw [show x-y=y by unfold y; module] at hh
  have hl := (real_inner_le_norm (H y-G y) y).trans (mul_le_mul_of_nonneg_right
    ((norm_sub_rev _ _).trans_le hx) (norm_nonneg _))
  rw [inner_sub_left] at hl
  have hn : ‖y‖ = 1/2*‖x‖ := by unfold y; rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  nlinarith only [hl,hh,hB y (E.smul_mem _ hE),p.nonneg h₁.1,
    congrArg (fun t : ℝ => b * t^2) hn]

theorem horizontal_inner :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v, ‖v‖ ≤ r → Real.sqrt h • v ∈ Q D f 0 h := by
  obtain ⟨M,hM,hm⟩ := p.upper
  let r := Real.sqrt (1 / (2*M))
  have hr : 0 < r := by unfold r; positivity
  have hr' : 2*M*r^2 = 1 := by
    unfold r
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hm
  have ht : Tendsto (fun h => Real.sqrt h * r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).mul_const r).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨r,hr,?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hδ)] with h hh hδ' v hv
  have hh' : 0 < h := hh
  let x := Real.sqrt h • v
  have hx : ‖x‖ ≤ Real.sqrt h*r := by
    rw [show ‖x‖ = Real.sqrt h * ‖v‖ by unfold x; rw [norm_smul,Real.norm_of_nonneg (by positivity)]]
    gcongr
  have h₁ := hb (show x ∈ ball (0:X) δ from by rw [mem_ball,dist_zero_right]; exact hx.trans_lt hδ')
  have h₂ := hb (show -x ∈ ball (0:X) δ from by rw [mem_ball,dist_zero_right,norm_neg]; exact hx.trans_lt hδ')
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hM.le
  rw [mul_pow,Real.sq_sqrt hh'.le] at h₃
  change x ∈ Q D f 0 h
  simp only [Q,mem_ofPred_eq,zero_add,zero_sub,p.zero,mul_zero,zero_add]
  have h₄ := h₂.2
  rw [norm_neg] at h₄
  exact ⟨h₁.1,h₂.1,by linarith only [h₁.2,h₄,h₃,congrArg (fun t => h*t) hr']⟩

theorem horizontal_outer (E : Submodule ℝ X)
    (hp : ∀ y ∈ E, y ≠ (0:X) → 0 < ⟪fderiv ℝ G 0 y,y⟫) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v ∈ E,
      Real.sqrt h • v ∈ Q D f 0 h → ‖v‖ ≤ R := by
  obtain ⟨m,hm,hb⟩ := p.lower_horizontal E hp
  refine ⟨Real.sqrt m⁻¹,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,p.shrink _ hb] with h hh hs v hv h₁
  have hh' : 0 < h := hh
  have h₂ := hs h₁ (E.smul_mem _ hv)
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hh'.le] at h₂
  have h₃ := h₁.2.2
  rw [zero_add,p.zero,mul_zero,zero_add] at h₃
  apply Real.le_sqrt (norm_nonneg _) (by positivity) |>.mpr
  rw [← one_div,le_div_iff₀ hm]
  apply le_of_mul_le_mul_left _ hh'
  linarith only [h₂,h₃,p.nonneg h₁.2.1]

theorem round (E : Submodule ℝ X)
    (hp : ∀ y ∈ E, y ≠ (0:X) → 0 < ⟪fderiv ℝ G 0 y,y⟫) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∃ L : ℝ → X ≃L[ℝ] X,
      ∀ᶠ h in 𝓝[>] (0:ℝ), Round E (Q D f 0 h) h α C (L h) := by
  obtain ⟨r,hr,hi⟩ := p.horizontal_inner
  obtain ⟨R,hR,ho⟩ := p.horizontal_outer E hp
  obtain ⟨α,C,hα,hC,he⟩ := exists_round E hr hR
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ L : X ≃L[ℝ] X, Round E (Q D f 0 h) h α C L := by
    filter_upwards [self_mem_nhdsWithin,hi,ho] with h hh hi' ho'
    exact he h hh _ (compact_Q p.compact p.lower 0 h) (convex_Q p.convex 0 h)
      (fun _ hv => Q_neg hv) (interior_Q p.convex p.inside hh) (fun v _ => hi' v) ho'
  classical
  let L (h : ℝ) := if h' : ∃ L : X ≃L[ℝ] X, Round E (Q D f 0 h) h α C L
    then h'.choose else ContinuousLinearEquiv.refl ℝ X
  refine ⟨α,C,hα,hC,L,?_⟩
  filter_upwards [hh] with h hh'
  rw [show L h = _ from dite_eq_left hh']
  exact hh'.choose_spec

end Profile
end Dar.Sections
