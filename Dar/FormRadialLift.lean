module

public import Dar.FormRadial

@[expose] public section

/-!
# Oriented affine lifts

The origin and linear part of the affine section form a frame
of ambient volume one. Two ordinary linear maps recover the
homogeneous coordinate and the affine coordinates. These data
determine the Jacobian and the denominator on every overlap.
-/

open TauCeti Module Metric Bundle Filter
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}

theorem affine_frame_volume (b : OrthonormalBasis (Fin (n+1)) ℝ
    (EuclideanSpace ℝ (Fin (n+1)))) (z : W) (L : EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] W)
    (x : EuclideanSpace ℝ (Fin (n+1))) :
    o.volumeForm (Fin.cons (z + L x) (L ∘ b)) = o.volumeForm (Fin.cons z (L ∘ b)) := by
  let φ := o.volumeForm.curryLeft
  have hz (i : Fin (n+1)) : φ (L (b i)) (L ∘ b) = 0 := by
    change o.volumeForm (Fin.cons (L (b i)) (L ∘ b)) = 0
    exact o.volumeForm.map_eq_zero_of_eq _ (i := 0) (j := i.succ) (by simp)
      (Fin.succ_ne_zero i).symm
  change φ (z + L x) (L ∘ b) = φ z (L ∘ b)
  rw [map_add,_root_.add_apply,add_eq_left,← b.sum_repr' x]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,hz,smul_zero,
    Finset.sum_const_zero]

structure RadialLift (o : Orientation ℝ W (Fin (n+1+1))) (D : SphereSection W n) where
  base : W
  L : EuclideanSpace ℝ (Fin (n+1)) →L[ℝ] W
  normal : W →L[ℝ] ℝ
  coords : W →L[ℝ] EuclideanSpace ℝ (Fin (n+1))
  radius : EuclideanSpace ℝ (Fin (n+1)) → ℝ
  positive : ∀ x, 0 < radius x
  lift : ∀ x, radius x • (D.P.ψ x : W) = base + L x
  plane : ∀ x, normal (base + L x) = 1
  read : ∀ x, coords (base + L x) = x
  oriented : o.volumeForm (Fin.cons base (L ∘ D.P.b)) = 1

namespace RadialLift

variable {D J : SphereSection W n} (A : RadialLift o D) (B : RadialLift o J)

theorem smooth_radius : ContDiff ℝ 3 A.radius := by
  have he : A.radius = fun y => ‖A.base + A.L y‖ := by
    funext y
    rw [← A.lift,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,abs_of_pos (A.positive y)]
  rw [he]
  apply (contDiff_const.add A.L.contDiff).norm ℝ
  intro y h
  have hx := A.plane y
  rw [h,map_zero] at hx
  exact zero_ne_one hx

theorem jacobian (x : EuclideanSpace ℝ (Fin (n+1))) :
    D.P.jacobian o.sphereOrientation x = (A.radius x ^ (n+2))⁻¹ := by
  have he := radial_jacobian o D.P.b ((D.P.smooth x).of_le (by norm_num))
    (A.smooth_radius.differentiable (by norm_num) x)
  have hl : A.radius • (fun y => (D.P.ψ y : W)) = fun y => A.base + A.L y := funext A.lift
  have hd := (A.L.hasFDerivAt (x := x)).const_add A.base
  rw [hl,hd.fderiv,A.lift] at he
  change o.volumeForm (Fin.cons (A.base + A.L x) (A.L ∘ D.P.b)) = _ at he
  rw [affine_frame_volume,A.oriented] at he
  exact eq_inv_of_mul_eq_one_right he.symm

include A in
theorem jacobian_pos (x : EuclideanSpace ℝ (Fin (n+1))) :
    0 < D.P.jacobian o.sphereOrientation x :=
  (A.jacobian x).symm ▸ inv_pos.mpr (pow_pos (A.positive x) _)

def ratio (x : EuclideanSpace ℝ (Fin (n+1))) : ℝ :=
  A.radius x / B.radius ((J.σ ∘ D.P.ψ) x)

theorem lift_eq {y : EuclideanSpace ℝ (Fin (n+1))} (hy : D.P.ψ y ∈ J.U) :
    A.base + A.L y = A.ratio B y • (B.base + B.L ((J.σ ∘ D.P.ψ) y)) := by
  rw [← A.lift,← B.lift,smul_smul,ratio,div_mul_cancel₀ _ (B.positive _).ne',
    Function.comp_apply,J.right _ hy]

theorem fractional {x : EuclideanSpace ℝ (Fin (n+1))} (hx : D.P.ψ x ∈ J.U) :
    Fractional (A.ratio B) (J.σ ∘ D.P.ψ) x := by
  refine fractional_of_affine (c := B.normal A.base) (L := B.normal.comp A.L)
    (d := B.coords A.base) (T := B.coords.comp A.L)
    (div_pos (A.positive x) (B.positive _)) ?_ ?_
  · filter_upwards [(D.P.smooth x).continuousAt.preimage_mem_nhds (J.isOpen.mem_nhds hx)]
      with y hy
    rw [ContinuousLinearMap.comp_apply,← map_add,A.lift_eq B hy,map_smul,B.plane,
      smul_eq_mul,mul_one]
  · filter_upwards [(D.P.smooth x).continuousAt.preimage_mem_nhds (J.isOpen.mem_nhds hx)]
      with y hy
    rw [ContinuousLinearMap.comp_apply,← map_add,A.lift_eq B hy,map_smul,B.read]
    rfl

end RadialLift

end

end Dar.Forms.Projective
