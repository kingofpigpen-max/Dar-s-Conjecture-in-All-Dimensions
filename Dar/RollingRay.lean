module

public import Dar.RollingGauss
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

@[expose] public section

/-!
# Differentiability along normal rays

Dilating the residual of the metric projection preserves the Gauss map.
Both the projection and its residual are contractions, so the derivative
of this dilation is invertible wherever the Gauss map is differentiable.
-/

open Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

variable {n : ℕ} {Y : ConvexBody (E n)} {x y : E n} {u : U n} {s t r : ℝ}

theorem coreDist_subgradient (hx : 0 < coreDist Y x) (y : E n) :
    ⟪gauss Y x,y-x⟫ ≤ coreDist Y y - coreDist Y x := by
  have h₁ := (mem_bundle_iff.mp (gauss_bundle hx)).inner_le (nearest_mem Y y)
  change ⟪gauss Y x,nearest Y y⟫ ≤ ⟪gauss Y x,nearest Y x⟫ at h₁
  have h₂ := real_inner_le_norm (gauss Y x) (y-nearest Y y)
  rw [norm_gauss hx,one_mul,inner_sub_right] at h₂
  have he := congrArg (fun z => ⟪gauss Y x,z⟫) (gauss_decomp Y x)
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_gauss hx] at he
  rw [inner_sub_right]
  change _ ≤ ‖y-nearest Y y‖ - coreDist Y x
  linarith only [h₁,h₂,he]

theorem coreDist_hasGradientAt (hx : 0 < coreDist Y x) :
    HasGradientAt (coreDist Y) (gauss Y x) x := by
  refine hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_iff_isLittleO.mpr
    (Asymptotics.IsLittleO.of_bound ?_))
  intro ε hε
  filter_upwards [(coreDist_continuous Y).continuousAt.eventually_const_lt hx,
    (gauss_continuousAt hx).tendsto.eventually (Metric.ball_mem_nhds _ hε)] with y hy hεy
  rw [dist_eq_norm] at hεy
  change ‖coreDist Y y - coreDist Y x - ⟪gauss Y x,y-x⟫‖ ≤ _
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (coreDist_subgradient hx y))]
  have h := coreDist_subgradient hy x
  rw [←neg_sub y x,inner_neg_right] at h
  refine le_trans ?_ ((real_inner_le_norm (gauss Y y-gauss Y x) (y-x)).trans
    (mul_le_mul_of_nonneg_right hεy.le (norm_nonneg _)))
  rw [inner_sub_left]
  linarith only [h]

/-- Dilation about the foot of the projection on each normal ray. -/
noncomputable def normalDilate (Y : ConvexBody (E n)) (r : ℝ) (y : E n) : E n :=
  nearest Y y + r • (y-nearest Y y)

theorem normalDilate_ray (hx : (u,x) ∈ bundle Y) (hs : 0 ≤ s) (r : ℝ) :
    normalDilate Y r (x+s • u.val) = x+(r*s) • u.val := by
  rw [normalDilate,nearest_ray hx hs,add_sub_cancel_left,smul_smul]

theorem normalDilate_inverse (hr : 0 < r) (hx : 0 < coreDist Y x) :
    normalDilate Y r (normalDilate Y r⁻¹ x) = x := by
  have hh := gauss_bundle hx
  conv_lhs => arg 3; arg 3; rw [←gauss_decomp Y x]
  rw [normalDilate_ray hh hx.le,normalDilate_ray hh (mul_pos (inv_pos.mpr hr) hx).le,
    mul_inv_cancel_left₀ hr.ne']
  exact gauss_decomp Y x

theorem gauss_normalDilate (hr : 0 < r) (hx : 0 < coreDist Y x) :
    gauss Y (normalDilate Y r x) = gauss Y x := by
  have hh := gauss_bundle hx
  conv_lhs => arg 2; arg 3; rw [←gauss_decomp Y x]
  rw [normalDilate_ray hh hx.le,gauss_ray hh (mul_pos hr hx)]

private theorem invertible_dilation (A B : E n →L[ℝ] E n) (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) (he : A + B = ContinuousLinearMap.id ℝ (E n)) (hr : 0 < r) :
    (A + r • B).toLinearMap.ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change A v + r • B v = 0 at hv
  have h₁ : A v = -(r • B v) := eq_neg_of_add_eq_zero_left hv
  have h₂ : (1-r) • B v = v := by
    have h := DFunLike.congr_fun he v
    change A v + B v = v at h
    rw [h₁] at h
    rw [sub_smul,one_smul,sub_eq_add_neg,add_comm]; exact h
  have h₃ := congrArg norm h₂
  rw [norm_smul] at h₃
  have ha := A.le_of_opNorm_le hA v
  have hb := B.le_of_opNorm_le hB v
  rw [h₁,norm_neg,norm_smul,Real.norm_of_nonneg hr.le,one_mul] at ha
  rw [one_mul] at hb
  have hz : ‖B v‖ = 0 := by
    rcases le_total r 1 with hr₁ | hr₁
    · rw [Real.norm_of_nonneg (sub_nonneg.mpr hr₁)] at h₃
      nlinarith only [h₃,hb,hr,norm_nonneg (B v)]
    · rw [Real.norm_of_nonpos (sub_nonpos.mpr hr₁)] at h₃
      linarith only [h₃,ha,norm_nonneg (B v)]
  rw [norm_eq_zero.mp hz,smul_zero] at h₂
  exact h₂.symm

private theorem differentiable_gauss_dilate (hx : 0 < coreDist Y x) (hr : 0 < r)
    (hd : DifferentiableAt ℝ (gauss Y) x) :
    DifferentiableAt ℝ (gauss Y) (normalDilate Y r x) := by
  let f := fun z => z - nearest Y z
  have hf : DifferentiableAt ℝ f x := by
    have h : f = fun z => coreDist Y z • gauss Y z := by
      ext z : 1
      exact (NormedSpace.norm_smul_normalize (z-nearest Y z)).symm
    rw [h]
    exact (coreDist_hasGradientAt hx).differentiableAt.smul hd
  have hp : DifferentiableAt ℝ (nearest Y) x := by
    have h : nearest Y = fun z => z - f z := by ext z : 1; simp [f]
    rw [h]
    exact differentiableAt_id.sub hf
  let A := fderiv ℝ (nearest Y) x
  let B := fderiv ℝ f x
  have he : A + B = ContinuousLinearMap.id ℝ (E n) := by
    have h := hp.hasFDerivAt.fun_add hf.hasFDerivAt
    rw [show (fun z => nearest Y z + f z) = id by ext z : 1; simp [f]] at h
    exact h.unique (hasFDerivAt_id _)
  have hi := invertible_dilation A B (norm_fderiv_le_of_lipschitz ℝ (nearest_lipschitz Y))
    (norm_fderiv_le_of_lipschitz ℝ (residual_lipschitz Y)) he hr
  let e := ContinuousLinearEquiv.ofBijective (A+r • B) hi
    (LinearMap.ker_eq_bot_iff_range_eq_top.mp hi)
  have hD : HasFDerivAt (normalDilate Y r) (e : E n →L[ℝ] E n) x :=
    hp.hasFDerivAt.fun_add (hf.hasFDerivAt.fun_const_smul r)
  have hx' : 0 < coreDist Y (normalDilate Y r x) := by
    conv_rhs => arg 2; arg 3; rw [←gauss_decomp Y x]
    rw [normalDilate_ray (gauss_bundle hx) hx.le,
      coreDist_ray (gauss_bundle hx) (mul_pos hr hx).le]
    exact mul_pos hr hx
  have hg : normalDilate Y r⁻¹ (normalDilate Y r x) = x := by
    simpa using normalDilate_inverse (inv_pos.mpr hr) hx
  have hg' : DifferentiableAt ℝ (normalDilate Y r⁻¹) (normalDilate Y r x) := by
    have hgc : Continuous (normalDilate Y r⁻¹) :=
      (nearest_lipschitz Y).continuous.add ((residual_lipschitz Y).continuous.const_smul r⁻¹)
    apply (HasFDerivAt.of_local_left_inverse (f := normalDilate Y r) (f' := e)
      hgc.continuousAt _ _).differentiableAt
    · rw [hg]; exact hD
    · exact ((coreDist_continuous Y).continuousAt.eventually_const_lt hx').mono
        fun _ hy => normalDilate_inverse hr hy
  have hdx : DifferentiableAt ℝ (gauss Y) (normalDilate Y r⁻¹ (normalDilate Y r x)) :=
    hg.symm ▸ hd
  apply (hdx.comp _ hg').congr_of_eventuallyEq
  exact ((coreDist_continuous Y).continuousAt.eventually_const_lt hx').mono
    fun _ hy => (gauss_normalDilate (inv_pos.mpr hr) hy).symm

theorem differentiable_gauss_ray (hx : (u,x) ∈ bundle Y) (hs : 0 < s) (ht : 0 < t) :
    DifferentiableAt ℝ (gauss Y) (x+s • u.val) ↔
      DifferentiableAt ℝ (gauss Y) (x+t • u.val) := by
  have h (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
      (hd : DifferentiableAt ℝ (gauss Y) (x+a • u.val)) :
      DifferentiableAt ℝ (gauss Y) (x+b • u.val) := by
    have h₀ : 0 < coreDist Y (x+a • u.val) := by rw [coreDist_ray hx ha.le]; exact ha
    simpa only [normalDilate_ray hx ha.le,div_mul_cancel₀ _ ha.ne'] using
      differentiable_gauss_dilate h₀ (div_pos hb ha) hd
  exact ⟨h s t hs ht,h t s ht hs⟩

end Dar.Boundary
