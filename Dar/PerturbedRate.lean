module

public import Dar.PerturbedMinimum

@[expose] public section

/-!
# Rate of decay of the penalty

Enlarging the reference sum increases its volume radius by at most
a factor of one plus a constant times the square of the parameter.
Comparison with the original minimum therefore bounds the ratio of
the penalty to the perturbed denominator by a constant times the
parameter.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Perturbed
open Competitor

variable {n : ℕ} {K₀ L₀ K L D : ConvexBody (E n)} {w ε : ℝ}

private theorem centered_upper (hn : 0 < n) (hD : (0 : E n) ∈ interior (D : Set (E n))) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ ε : ℝ, v (Z ε D) ≤ (1 + b * ε^2) * v D := by
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hD)
  let b := width D / r
  have hb : 0 ≤ b := div_nonneg (width_nonneg D) hr.le
  refine ⟨b,hb,fun ε => ?_⟩
  have hp : 0 ≤ 1 + b * ε^2 := by positivity
  rw [← v_smul hn hp]
  apply v_mono
  apply le_iff_forall_innerSupportFun_sphere_le.mpr
  intro u
  have hu := mem_sphere_zero_iff_norm.mp u.property
  have hm : r • u.val ∈ D := hball (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le,hu,mul_one])
  have hl := D.inner_le_innerSupportFun u.val hm
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one] at hl
  have hσ : 0 ≤ σ ε D := mul_nonneg (sq_nonneg ε) (width_nonneg D)
  rw [Z,innerSupportFun_add,innerSupportFun_smul hσ,innerSupportFun_unitBall,hu,mul_one,
    innerSupportFun_smul hp,add_mul,one_mul]
  apply add_le_add_right
  have he : σ ε D = b * ε^2 * r := by
    rw [σ,show b = width D / r from rfl,mul_comm (width D / r),mul_assoc,div_mul_cancel₀ _ hr.ne']
  rw [he]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

theorem upper_Z (hn : 0 < n) (hD : (interior (D : Set (E n))).Nonempty) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ ε : ℝ, v (Z ε D) ≤ (1 + b * ε^2) * v D := by
  obtain ⟨x,hx⟩ := hD
  have hi : (0 : E n) ∈ interior (↑(-x +ᵥ D) : Set (E n)) := by
    rw [coe_vadd,interior_vadd]
    exact ⟨x,hx,neg_add_cancel x⟩
  obtain ⟨b,hb,h⟩ := centered_upper hn hi
  exact ⟨b,hb,fun ε => by simpa only [Z_vadd,v_vadd] using h ε⟩

private theorem sum_interior (h : Normalized K L) :
    (interior (↑(K+L) : Set (E n))).Nonempty := by
  rw [coe_add]
  obtain ⟨x,hx⟩ := h.left
  obtain ⟨y,hy⟩ := h.right
  exact ⟨x+y,(interior_maximal (add_subset_add interior_subset interior_subset)
    isOpen_interior.add_right) (add_mem_add hx hy)⟩

private noncomputable def baseline (w : ℝ) (K L : ConvexBody (E n)) :=
  v (K+L) / (v K * v L) ^ w

private theorem baseline_pos (hn : 0 < n) (h : Normalized K L) (w : ℝ) :
    0 < baseline w K L :=
  div_pos (h.sum_pos hn) (Real.rpow_pos_of_pos h.product_pos _)

private theorem baseline_le (hw : 1/2 < w) (hw' : w < 1)
    (h₀ : Minimizer w 0 K₀ L₀ K₀ L₀) (h : Normalized K L) :
    baseline w K₀ L₀ * (v K * v L) ^ w ≤ v (K+L) := by
  have hp := Real.rpow_pos_of_pos h.product_pos w
  have he (X Y : ConvexBody (E n)) : T w 0 K₀ L₀ X Y 1 = (v X * v Y) ^ w := by
    rw [T,Real.one_rpow,mul_one,zero_mul,sub_zero]
  have hh := h₀.minimal K L h (by rw [he]; exact hp)
  rw [quotient,quotient,Z_zero,Z_zero,he,he,mul_div_assoc,mul_div_assoc,
    mul_le_mul_iff_right₀ (c_pos hw hw')] at hh
  exact (le_div_iff₀ hp).mp hh

private theorem comparison (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (h₀ : Normalized K₀ L₀) (h : Minimizer w ε K₀ L₀ K L)
    {b : ℝ} (hZ : v (Z ε (K₀+L₀)) ≤ (1 + b * ε^2) * v (K₀+L₀)) :
    Sublevel w ε (baseline w K₀ L₀ * (1 + b * ε^2)) K₀ L₀ K L := by
  apply (sublevel_iff hw hw' h.toNormalized h.positive).mpr
  refine (h.minimal K₀ L₀ h₀ (h₀.self_pos hn w ε)).trans ?_
  rw [quotient,h₀.self_T hn,mul_div_assoc,mul_le_mul_iff_right₀ (c_pos hw hw'),
    baseline,div_mul_eq_mul_div,mul_comm (v (K₀+L₀))]
  exact div_le_div_of_nonneg_right hZ (Real.rpow_nonneg h₀.product_pos.le _)

/-- Uniform bounds for the product of the volume radii and the ratio
of the penalty to the perturbation parameter. -/
theorem uniform_bounds (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (h₀ : Minimizer w 0 K₀ L₀ K₀ L₀) :
    ∃ M A : ℝ, 0 < M ∧ 0 ≤ A ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
      ∀ K L : ConvexBody (E n), Minimizer w ε K₀ L₀ K L →
        v K * v L ≤ M ∧ J K₀ L₀ K L ≤ A * ε := by
  have hp : 0 < n := by omega
  obtain ⟨b,hb,hZ⟩ := upper_Z hp (sum_interior h₀.toNormalized)
  let B := baseline w K₀ L₀
  have hB : 0 < B := baseline_pos hp h₀.toNormalized _
  let M := (B * (1+b)) ^ (1-w)⁻¹
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,b * M^w,hM,by positivity,?_⟩
  rintro ε ⟨hε,hε'⟩ K L h
  have hs := comparison hn hw hw' h₀.toNormalized h (hZ ε)
  have hl : Sublevel w ε (B * (1+b)) K₀ L₀ K L := by
    refine ⟨h.toNormalized,hs.bound.trans (mul_le_mul_of_nonneg_right ?_ h.positive.le)⟩
    have hsq : ε^2 ≤ 1 := by nlinarith
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_of_le_one_right hb hsq) _) hB.le
  have ht : v K * v L ≤ M := hl.product_le hn hw' h₀.toNormalized hε.le (by positivity)
  refine ⟨ht,?_⟩
  have hu : (v K * v L)^w ≤ (1+b*ε^2) * T w ε K₀ L₀ K L 1 := by
    apply le_of_mul_le_mul_left _ hB
    rw [← mul_assoc]
    exact (baseline_le hw hw' h₀ h.toNormalized).trans ((v_le_Z ε _).trans hs.bound)
  have hpen : J K₀ L₀ K L ≤ b * T w ε K₀ L₀ K L 1 * ε := by
    apply le_of_mul_le_mul_left _ hε
    have he : ε * J K₀ L₀ K L = (v K * v L)^w - T w ε K₀ L₀ K L 1 := by
      rw [T,Real.one_rpow,mul_one,sub_sub_cancel]
    rw [he]
    linarith only [hu]
  exact hpen.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((T_le hn h₀.toNormalized hε.le _ _ _).trans
      (Real.rpow_le_rpow h.toNormalized.product_pos.le ht (by linarith))) hb) hε.le)

end Dar.Perturbed
