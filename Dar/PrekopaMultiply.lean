module

public import Dar.PrekopaNakano

@[expose] public section

/-!
# Multiplication by a scalar log-concave factor

For a scalar depending on one affine coordinate, the change in the
curvature is a multiple of the quadratic form of the contracted
direction. Its coefficient has the sign of the negative logarithmic
second derivative of the factor.
-/

open scoped RealInnerProductSpace

namespace Dar.Prekopa

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : Operator E} {D : First X E} {H : Second X E}

noncomputable def mulFirst (A : Operator E) (D : First X E) (r : X → ℝ)
    (s t : ℝ) (d : X) : Operator E := s • D d + (t*r d) • A

noncomputable def mulSecond (A : Operator E) (D : First X E) (H : Second X E) (r : X → ℝ)
    (s t w : ℝ) (d e : X) : Operator E :=
  s • H d e + (t*r d) • D e + (t*r e) • D d + (w*r d*r e) • A

namespace Nakano

variable {s t w : ℝ} (r : X → ℝ) {m : ℕ} (d : Fin m → X) (v : Fin m → E)

private theorem mixed (h : Nakano A D H) (i j : X) (x y : E) :
    ⟪mulSecond A D H r s t w i j x,y⟫ = ⟪mulSecond A D H r s t w j i y,x⟫ := by
  have he (i : X) : ⟪D i x,y⟫ = ⟪D i y,x⟫ := (h.symm i x y).trans (real_inner_comm _ _)
  have ha : ⟪A x,y⟫ = ⟪A y,x⟫ := (h.positive.isSymmetric x y).trans (real_inner_comm _ _)
  simp only [mulSecond,add_apply,smul_apply,
    inner_add_left,real_inner_smul_left]
  rw [h.flip i j x y,he i,he j,ha]
  ring

private theorem contract (h : Nakano A D H) (s t w : ℝ) :
    (∑ i, ∑ j, ⟪mulSecond A D H r s t w (d i) (d j) (v j),v i⟫) =
      s * (∑ i, ∑ j, ⟪H (d i) (d j) (v j),v i⟫) +
      2*t*⟪∑ i, D (d i) (v i),∑ i, r (d i) • v i⟫ +
      w*⟪A (∑ i, r (d i) • v i),∑ i, r (d i) • v i⟫ := by
  have ht : (∑ i, ∑ j, t*r (d j) * ⟪D (d i) (v j),v i⟫) =
      (∑ i, ∑ j, t*r (d i) * ⟪D (d j) (v j),v i⟫) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (_ * ·) ((h.symm (d j) (v i) (v j)).trans (real_inner_comm _ _))
  simp only [mulSecond,add_apply,smul_apply,
    inner_add_left,real_inner_smul_left,Finset.sum_add_distrib]
  rw [ht]
  simp only [map_sum,map_smul,inner_sum,sum_inner,real_inner_smul_right,
    real_inner_smul_left,Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem square (h : Nakano A D H) (hs : 0 < s) (hw : s*w ≤ t^2) (u z : E) :
    s*⟪A z,z⟫ + 2*t*⟪A z,u⟫ + w*⟪A u,u⟫ ≤
      ⟪(s • A) (z + (t/s) • u),z + (t/s) • u⟫ := by
  have ha : ⟪A u,z⟫ = ⟪A z,u⟫ := (h.positive.isSymmetric u z).trans (real_inner_comm _ _)
  simp only [smul_apply,map_add,map_smul,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,ha]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hw (h.positive.inner_nonneg_left u)]

theorem multiply (h : Nakano A D H) (hs : 0 < s) (hw : s*w ≤ t^2) :
    Nakano (s • A) (mulFirst A D r s t) (mulSecond A D H r s t w) := by
  have hp : (s • A).IsPositive := by
    refine (ContinuousLinearMap.isPositive_iff _).mpr ⟨h.positive.isSymmetric.smul
      (c := s) (by simp),fun x => ?_⟩
    rw [smul_apply,real_inner_smul_left]
    exact mul_nonneg hs.le (h.positive.inner_nonneg_left x)
  refine ⟨hp,?_,?_,h.mixed r,?_⟩
  · intro x hx
    rw [smul_apply,real_inner_smul_left]
    exact mul_pos hs (h.definite _ hx)
  · intro i
    exact ((h.symm i).smul (c := s) (by simp)).add
      (h.positive.isSymmetric.smul (c := t*r i) (by simp))
  · intro m d v z he
    let u := ∑ i, r (d i) • v i
    let y := z - (t/s) • u
    have he' : s • A z = s • (∑ i, D (d i) (v i)) + t • A u := by
      simpa only [mulFirst,smul_apply,add_apply,
        u,map_sum,map_smul,Finset.smul_sum,smul_smul,Finset.sum_add_distrib] using he
    have hy : A y = ∑ i, D (d i) (v i) := by
      apply smul_right_injective E hs.ne'
      dsimp only
      rw [show y = z - (t/s) • u from rfl,map_sub,map_smul,smul_sub,smul_smul,
        mul_div_cancel₀ _ hs.ne',he',add_sub_cancel_right]
    rw [h.contract r d v,← hy]
    refine (add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_left (h.bound m d v y hy) hs.le) _) _).trans ?_
    simpa only [y,sub_add_cancel] using h.square hs hw u y

end Nakano

end Dar.Prekopa
