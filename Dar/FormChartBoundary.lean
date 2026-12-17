module

public import Dar.FormNormalFrame

@[expose] public section

/-!
# The chart flux on an oriented boundary

The boundary is the regular level of a function `f`. Its outward
normal need only be specified up to positive scale. The estimate
applies to every oriented tangent frame and to every smooth form
whose contraction by the normal vanishes along the level.
-/

open Module ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {F H f : V → ℝ} {x : V} {N : V → V} {α : V → Form V (k+1)}

theorem chart_boundary (hf : ContDiffAt ℝ 1 f x)
    (hF : DifferentiableAt ℝ F x) (hx : 0 < F x) (hH : ContDiffAt ℝ 2 H x)
    (hp : ∀ v : V, v ≠ 0 → 0 < metric F H x v v)
    (hα : DifferentiableAt ℝ α x) (hN : DifferentiableAt ℝ N x)
    (hr : fderiv ℝ f x (N x) ≠ 0)
    (hn : ∀ v, metric F H x v (N x) = 0 → fderiv ℝ f x v = 0)
    (hs : ∀ v, fderiv ℝ f x v = 0 → 0 ≤ metric F H x v (shape F N x 1 v))
    (hzero : ∀ᶠ y in 𝓝 x, f y = f x → (α y).curryLeft (N y) = 0)
    {z : Fin n → V} (hz : ∀ i, fderiv ℝ f x (z i) = 0)
    (ho : 0 ≤ (chartVolume b).curryLeft (N x) z) :
    chartFlux b F H α x z ≤ 0 := by
  have hw : N x ≠ 0 := fun he => hr (by rw [he,map_zero])
  obtain ⟨A,s,hs',hg,hj⟩ := exists_normal_frame b hH hp hx hw 0
  have hreg : fderiv ℝ f x (A (b 0)) ≠ 0 := by
    rw [hj,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact mul_ne_zero hs'.ne' (mul_ne_zero hx.ne' hr)
  have ht (i : Fin (n+1)) (hi : i ≠ 0) : fderiv ℝ f x (A (b i)) = 0 := by
    apply hn
    have he := hg (b i) (b 0)
    rw [hj,← tensor_inner,real_inner_smul_right,real_inner_smul_right,
      tensor_inner,orthonormal_iff_ite.mp b.orthonormal,ite_eq_right hi] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hs'.ne')).resolve_left hx.ne'
  have ho' : 0 ≤ (chartVolume b).curryLeft (A (b 0)) z := by
    rw [hj,map_smul,map_smul,ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_nonneg hs'.le (mul_nonneg hx.le ho)
  apply chartFlux_nonpos b hx hg hreg ht hz ho'
  apply flux_nonpos b _ _ 0 _ (fun i => A.inverse (shape F N x s (A (b i))))
  · exact fun i hi => chartFirst_tangent b (normalized_invertible hg) hf hr hα hF hx.ne'
      hN hj hzero (ht i hi)
  · exact tangent_shape b hg hs'.le ht hs
  · rw [curry_pull,hj,map_smul,map_smul,hzero.self_of_nhds rfl,smul_zero,smul_zero]
    rfl

/-- A quantitative sufficient condition for the sign of the shape
operator, in the fixed Euclidean norm of the chart. -/
theorem chart_shape_nonneg (hx : 0 < F x) {a : ℝ}
    (hlo : ∀ v : V, a * ‖v‖ ^ 2 ≤ ⟪hessian H x v,v⟫)
    (hn : 0 ≤ -fderiv ℝ F x (N x))
    (hs : F x * ‖hessian H x‖ * ‖fderiv ℝ N x‖ ≤ a * (-fderiv ℝ F x (N x)))
    (v : V) : 0 ≤ metric F H x v (shape F N x 1 v) := by
  have he : -⟪hessian H x v,fderiv ℝ N x v⟫ ≤
      ‖hessian H x‖ * ‖fderiv ℝ N x‖ * ‖v‖ ^ 2 := by
    calc
      _ ≤ |⟪hessian H x v,fderiv ℝ N x v⟫| := neg_le_abs _
      _ ≤ ‖hessian H x v‖ * ‖fderiv ℝ N x v‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖hessian H x‖ * ‖v‖) * (‖fderiv ℝ N x‖ * ‖v‖) :=
        mul_le_mul ((hessian H x).le_opNorm v) ((fderiv ℝ N x).le_opNorm v)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [← tensor_inner,tensor_hessian,_root_.smul_apply,real_inner_smul_left]
  apply mul_nonneg (inv_pos.mpr hx).le
  simp only [shape,one_smul,_root_.sub_apply,_root_.smul_apply,id_apply,inner_sub_right,
    real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left he hx.le,
    mul_le_mul_of_nonneg_right hs (sq_nonneg ‖v‖),mul_le_mul_of_nonneg_right (hlo v) hn]

end

end Dar.Forms.Projective
