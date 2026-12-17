module

public import Dar.FormFlux
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# The projective connection in an affine chart

Here `F` and `H` are the restrictions of degree-one functions to the
affine hyperplane with last coordinate one. In these coordinates
the immersion is `(x,1) / F(x)`. The connection and the two Hessian
tensors are computed using ordinary differentiation in the chart.
-/

open Module
open scoped RealInnerProductSpace ContDiff

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F H : V → ℝ} {x : V}

def rate (F : V → ℝ) (x v : V) : ℝ := fderiv ℝ F x v / F x

def metric (F H : V → ℝ) (x v w : V) : ℝ := fderiv ℝ (fderiv ℝ H) x v w / F x

def connection (F : V → ℝ) (x v w : V) : V :=
  -(rate F x v • w + rate F x w • v)

theorem torsion (F : V → ℝ) (x v w : V) : connection F x v w = connection F x w v := by
  simp only [connection,add_comm]

theorem symmetric (hH : ContDiffAt ℝ 2 H x) (F : V → ℝ) (v w : V) :
    metric F H x v w = metric F H x w v := by
  unfold metric
  rw [hH.isSymmSndFDerivAt (by simp) v w]

theorem line (x v : V) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [zero_add,one_smul] using! (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id' (0 : ℝ)).smul_const v)

theorem along {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : V → W}
    (hg : DifferentiableAt ℝ g x) (v : V) :
    HasDerivAt (fun t : ℝ => g (x + t • v)) (fderiv ℝ g x v) 0 := by
  have h : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by simpa using hg.hasFDerivAt
  exact h.comp_hasDerivAt _ (line x v)

theorem rate_derivative (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0) (v w : V) :
    HasDerivAt (fun t : ℝ => rate F (x + t • v) w)
      (metric F F x v w - rate F x v * rate F x w) 0 := by
  have hf := hF.differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hw := (along hd v).clm_apply (hasDerivAt_const 0 w)
  refine (hw.fun_div (along hf v) (by simpa using hx)).congr_deriv ?_
  simp only [metric,rate,zero_smul,add_zero,map_zero]
  field_simp

theorem connection_derivative (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0) (v w z : V) :
    HasDerivAt (fun t : ℝ => connection F (x + t • v) w z)
      (-((metric F F x v w - rate F x v * rate F x w) • z +
        (metric F F x v z - rate F x v * rate F x z) • w)) 0 :=
  (((rate_derivative hF hx v w).smul_const z).add
    ((rate_derivative hF hx v z).smul_const w)).neg

theorem rate_connection (F : V → ℝ) (x w z : V) :
    rate F x (connection F x w z) = -(2 * rate F x w * rate F x z) := by
  simp only [rate,connection,map_neg,map_add,map_smul,smul_eq_mul]
  ring

/-- The curvature endomorphism with the convention [D_v,D_w]. -/
theorem curvature (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0) (v w z : V) :
    deriv (fun t : ℝ => connection F (x + t • v) w z) 0 -
      deriv (fun t : ℝ => connection F (x + t • w) v z) 0 +
      connection F x v (connection F x w z) - connection F x w (connection F x v z) =
    metric F F x w z • v - metric F F x v z • w := by
  rw [(connection_derivative hF hx v w z).deriv,(connection_derivative hF hx w v z).deriv,
    symmetric hF F v w]
  have hn (a b c : V) : connection F x a (connection F x b c) =
      -(rate F x a • connection F x b c + (-(2 * rate F x b * rate F x c)) • a) := by
    rw [← rate_connection]; rfl
  rw [hn,hn]
  unfold connection
  module

private theorem apply_const {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℝ → V →L[ℝ] W} {D : V →L[ℝ] W} (hg : HasDerivAt g D 0) (z : V) :
    HasDerivAt (fun t => g t z) (D z) 0 := by
  simpa using hg.clm_apply (hasDerivAt_const 0 z)

private theorem quotient {a b : ℝ → ℝ} {a' b' : ℝ} (ha : HasDerivAt a a' 0)
    (hb : HasDerivAt b b' 0) (h : b 0 ≠ 0) :
    HasDerivAt (fun t => a t / b t) (a' / b 0 - b' / b 0 * (a 0 / b 0)) 0 := by
  refine (ha.fun_div hb h).congr_deriv ?_
  field_simp

private theorem along_bilinear {B : V → V →L[ℝ] V →L[ℝ] ℝ}
    (h : DifferentiableAt ℝ B x) (v w z : V) :
    HasDerivAt (fun t : ℝ => B (x + t • v) w z) (fderiv ℝ B x v w z) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => B (x + t • v)) (fderiv ℝ B x v) 0 :=
    along (W := V →L[ℝ] V →L[ℝ] ℝ) (g := B) h v
  have h₂ : HasDerivAt (fun t : ℝ => B (x + t • v) w) (fderiv ℝ B x v w) 0 :=
    apply_const (W := V →L[ℝ] ℝ) (g := fun t : ℝ => B (x + t • v))
      (D := fderiv ℝ B x v) h₁ w
  exact apply_const (W := ℝ) (g := fun t : ℝ => B (x + t • v) w)
    (D := fderiv ℝ B x v w) h₂ z

theorem metric_derivative (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) (v w z : V) :
    HasDerivAt (fun t : ℝ => metric F H (x + t • v) w z)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ H)) x v w z / F x - rate F x v * metric F H x w z) 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ H)) x :=
    ((hH.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd' := along_bilinear hd v w z
  simpa only [zero_smul,add_zero] using!
    quotient hd' (along hF v) (by simpa using hx)

def metricCovariant (F H : V → ℝ) (x v w z : V) : ℝ :=
  deriv (fun t : ℝ => metric F H (x + t • v) w z) 0 -
    metric F H x (connection F x v w) z - metric F H x w (connection F x v z)

theorem metricCovariant_eq (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) (v w z : V) :
    metricCovariant F H x v w z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ H)) x v w z / F x +
      rate F x v * metric F H x w z + rate F x w * metric F H x v z +
      rate F x z * metric F H x w v := by
  unfold metricCovariant
  rw [(metric_derivative hF hx hH v w z).deriv]
  simp only [metric,connection,map_neg,map_add,map_smul,_root_.neg_apply,
    _root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

/-- Codazzi for the affine connection and the normalized Hessian. -/
theorem codazzi (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) (v w z : V) :
    metricCovariant F H x v w z = metricCovariant F H x w v z := by
  have he : fderiv ℝ (fderiv ℝ (fderiv ℝ H)) x v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ H)) x w v :=
    (hH.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) v w
  rw [metricCovariant_eq hF hx hH,metricCovariant_eq hF hx hH,he,
    symmetric (hH.of_le (by norm_num)) F v w]
  ring

end

end Dar.Forms.Projective
