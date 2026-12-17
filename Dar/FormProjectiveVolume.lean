module

public import Dar.FormProjective

@[expose] public section

/-!
# Parallel volume and weighted area in a projective chart

The connection preserves the density F^(-m-1). Dividing the
determinant of the normalized Hessian by this density gives the
weight F det(Hess H) relative to ordinary coordinate volume.
-/

open Module
open scoped RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype ι] (b : OrthonormalBasis ι ℝ V) {x : V} {F H : V → ℝ}

theorem connection_trace (F : V → ℝ) (x v : V) :
    ∑ i, ⟪b i,connection F x v (b i)⟫ =
      -((Fintype.card ι : ℝ) + 1) * rate F x v := by
  have h : ∑ i, rate F x (b i) * ⟪b i,v⟫ = rate F x v := by
    simp only [rate,div_mul_eq_mul_div,← Finset.sum_div]
    congr 1
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using
      congrArg (fderiv ℝ F x) (b.sum_repr' v)
  simp only [connection,inner_neg_right,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,mul_one,Finset.sum_neg_distrib,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,h]
  ring

def density (m : ℕ) (F : V → ℝ) (x : V) : ℝ := (F x ^ (m+1))⁻¹

theorem density_derivative (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0) (v : V) :
    HasDerivAt (fun t : ℝ => density (Fintype.card ι) F (x+t • v))
      (density (Fintype.card ι) F x * ∑ i, ⟪b i,connection F x v (b i)⟫) 0 := by
  rw [connection_trace]
  unfold density
  refine (((along hF v).fun_pow (Fintype.card ι + 1)).inv
    (by simpa using pow_ne_zero (Fintype.card ι + 1) hx)).congr_deriv ?_
  simp only [rate,zero_smul,add_zero,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

def hessianMatrix (H : V → ℝ) (x : V) : Matrix ι ι ℝ :=
  Matrix.of fun i j => fderiv ℝ (fderiv ℝ H) x (b i) (b j)

def metricMatrix (F H : V → ℝ) (x : V) : Matrix ι ι ℝ :=
  Matrix.of fun i j => metric F H x (b i) (b j)

theorem matrix_eq (F H : V → ℝ) (x : V) :
    metricMatrix b F H x = (F x)⁻¹ • hessianMatrix b H x := by
  ext i j
  simp [metricMatrix,hessianMatrix,metric,div_eq_mul_inv,mul_comm]

variable [DecidableEq ι]

theorem weighted_volume (hx : F x ≠ 0) (H : V → ℝ) :
    (metricMatrix b F H x).det / density (Fintype.card ι) F x =
      F x * (hessianMatrix b H x).det := by
  rw [matrix_eq,Matrix.det_smul,density,inv_pow,pow_succ]
  field_simp

end

end Dar.Forms.Projective
