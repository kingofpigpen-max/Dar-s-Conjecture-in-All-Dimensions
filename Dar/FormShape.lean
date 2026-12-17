module

public import Dar.FormProjectiveVolume

@[expose] public section

/-!
# The boundary term in projective coordinates

In differentiating the zero normal contraction we may use any
normal field which has unit length at the point of evaluation.
Taking a constant multiple of `F • N` cancels the normal term in
the covariant derivative.
-/

open Module
open scoped RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {x : V} {F : V → ℝ} {N : V → V}

def shape (F : V → ℝ) (N : V → V) (x : V) (s : ℝ) : V →L[ℝ] V :=
  s • (F x • fderiv ℝ N x - fderiv ℝ F x (N x) • ContinuousLinearMap.id ℝ V)

/-- The scalar `s` is fixed at the chosen boundary point. -/
theorem normal_derivative (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0)
    (hN : DifferentiableAt ℝ N x) (s : ℝ) (v : V) :
    deriv (fun t : ℝ => s • F (x + t • v) • N (x + t • v)) 0 +
    connection F x v (s • F x • N x) = shape F N x s v := by
  have h := ((along hF v).smul (along hN v)).const_smul s
  erw [h.deriv]
  simp only [shape,connection,rate,zero_smul,add_zero,map_smul,smul_eq_mul,
    ContinuousLinearMap.id_apply,_root_.sub_apply,_root_.smul_apply]
  have h₁ : (fderiv ℝ F x v / F x) • s • F x • N x = s • fderiv ℝ F x v • N x := by
    rw [smul_smul,smul_smul,smul_smul]
    congr 1
    field_simp
  have h₂ : s * (F x * fderiv ℝ F x (N x)) / F x = s * fderiv ℝ F x (N x) := by
    field_simp
  rw [h₁,h₂]
  module

/-- The symmetric part is nonnegative whenever the normal
derivative of the defining function dominates the error in the
variation of the unscaled normal. -/
theorem shape_nonneg (hx : 0 ≤ F x) {s : ℝ} (hs : 0 ≤ s)
    (h : F x * ‖fderiv ℝ N x‖ ≤ -fderiv ℝ F x (N x)) (v : V) :
    0 ≤ ⟪v,shape F N x s v⟫ := by
  simp only [shape,_root_.smul_apply,_root_.sub_apply,ContinuousLinearMap.id_apply,
    inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  apply mul_nonneg hs
  have ha : -⟪v,fderiv ℝ N x v⟫ ≤ ‖fderiv ℝ N x‖ * ‖v‖ ^ 2 := by
    calc
      _ ≤ |⟪v,fderiv ℝ N x v⟫| := neg_le_abs _
      _ ≤ ‖v‖ * ‖fderiv ℝ N x v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖fderiv ℝ N x‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ N x).le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  linarith only [mul_le_mul_of_nonneg_left ha hx,
    mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)]

variable [Fintype ι] (b : OrthonormalBasis ι ℝ V)

theorem shape_matrix_nonneg (hx : 0 ≤ F x) {s : ℝ} (hs : 0 ≤ s)
    (h : F x * ‖fderiv ℝ N x‖ ≤ -fderiv ℝ F x (N x)) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, ⟪b j,shape F N x s (b i)⟫ * c j * c i := by
  have hp := shape_nonneg hx hs h (∑ i, c i • b i)
  rw [map_sum,inner_sum] at hp
  simp only [map_smul,real_inner_smul_right,sum_inner,real_inner_smul_left] at hp
  convert hp using 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {k : ℕ}

/-- Boundary sign for the weighted flux under a quantitative
curvature bound, expressed directly in terms of the defining function. -/
theorem projective_flux_nonpos [FiniteDimensional ℝ V] (α : Form V (k+1)) (D : ι → Form V (k+1)) (n : ι)
    (hn : α.curryLeft (b n) = 0) (hx : 0 ≤ F x) {s : ℝ} (hs : 0 ≤ s)
    (h : F x * ‖fderiv ℝ N x‖ ≤ -fderiv ℝ F x (N x))
    (ht : ∀ i, i ≠ n → (D i).curryLeft (b n) = -α.curryLeft (shape F N x s (b i))) :
    flux b α D n ≤ 0 :=
  flux_nonpos b α D n hn (fun i => shape F N x s (b i)) ht
    (fun c _ => shape_matrix_nonneg b hx hs h c)

/-- The required comparison holds uniformly at small levels. The
parameter `a` permits the regular level to have equation F = τ a. -/
theorem small_level {A B C : ℝ} (hA : 0 < A) (hC : 0 < C)
    {a τ : ℝ} (ha : a ≤ A) (hτ : 0 < τ) (hsmall : τ ≤ B / (A * C))
    (hx : 0 ≤ F x) (hlevel : F x = τ * a)
    (hd : ‖fderiv ℝ N x‖ ≤ C) (hn : B ≤ -fderiv ℝ F x (N x)) :
    F x * ‖fderiv ℝ N x‖ ≤ -fderiv ℝ F x (N x) := by
  calc
    _ ≤ F x * C := mul_le_mul_of_nonneg_left hd hx
    _ ≤ τ * A * C := mul_le_mul_of_nonneg_right
      (hlevel.le.trans (mul_le_mul_of_nonneg_left ha hτ.le)) hC.le
    _ ≤ B := by rw [mul_assoc]; exact (le_div_iff₀ (by positivity)).mp hsmall
    _ ≤ _ := hn

end

end Dar.Forms.Projective
