module

public import Dar.CommonMean
public import Dar.PrekopaSegment

@[expose] public section

/-!
# From a comparison on a face to the ambient curvature inequality

On a fixed face the changing part of the form lives on a quotient
of the ambient exterior space. The quotient may have dimension zero.
The two scale factors come from dilating the bodies by the inverses
of the two respective weights.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary
open Competitor Perturbed GeometricMean

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {w : ℝ} {r : ℕ} {X Y D : V →L[ℝ] V} {J₀ J₁ J : W →L[ℝ] W}

theorem face_scale (hw : w ∈ Ioo (0:ℝ) 1) (r : ℕ) :
    ((1-w)^r)^(1-w) * (w^r)^w = c w^r := by
  have ht := sub_nonneg.mpr hw.2.le
  rw [c,mul_pow,mul_comm,← Real.rpow_natCast_mul ht,← Real.rpow_natCast_mul hw.1.le,
    mul_comm (r : ℝ),mul_comm (r : ℝ),Real.rpow_mul_natCast ht,Real.rpow_mul_natCast hw.1.le]

theorem mean_of_face (hw : w ∈ Ioo (0:ℝ) 1)
    (T : V →ₗ[ℝ] W) (hs : Function.Surjective T)
    (h₀ : J₀.IsPositive) (h₁ : J₁.IsPositive)
    (hx : ∀ x, ⟪X x,x⟫ = (1-w)^r * ⟪J₀ (T x),T x⟫)
    (hy : ∀ x, ⟪Y x,x⟫ = w^r * ⟪J₁ (T x),T x⟫)
    (hd : ∀ x, ⟪D x,x⟫ = ⟪J (T x),T x⟫)
    (h : ∀ y, mean w (fun z => ⟪J₀ z,z⟫) (fun z => ⟪J₁ z,z⟫) y ≤ ⟪J y,y⟫)
    (x : V) : mean w (fun y => ⟪X y,y⟫) (fun y => ⟪Y y,y⟫) x ≤ c w^r * ⟪D x,x⟫ := by
  let F (y : W) := (1-w)^r * ⟪J₀ y,y⟫
  let G (y : W) := w^r * ⟪J₁ y,y⟫
  rw [show (fun y => ⟪X y,y⟫) = F ∘ T from funext hx,
    show (fun y => ⟪Y y,y⟫) = G ∘ T from funext hy,
    GeometricMean.congruence T hs T.map_sub w x,hd]
  have ht := sub_nonneg.mpr hw.2.le
  have he : mean w F G (T x) = ((1-w)^r)^(1-w) * (w^r)^w *
      mean w (fun z => ⟪J₀ z,z⟫) (fun z => ⟪J₁ z,z⟫) (T x) :=
    GeometricMean.rescale h₀.toLinearMap h₁.toLinearMap hw
      (pow_nonneg ht r) (pow_nonneg hw.1.le r) _
  rw [he,face_scale hw]
  exact mul_le_mul_of_nonneg_left (h (T x)) (pow_nonneg
    (mul_nonneg (Real.rpow_nonneg hw.1.le _) (Real.rpow_nonneg ht _)) r)

theorem mean_of_path (hw : w ∈ Ioo (0:ℝ) 1)
    (T : V →ₗ[ℝ] W) (hs : Function.Surjective T)
    {P P' P'' : ℝ → W →L[ℝ] W} (hp : Prekopa.PositivePath P P' P'')
    (hx : ∀ x, ⟪X x,x⟫ = (1-w)^r * ⟪P 0 (T x),T x⟫)
    (hy : ∀ x, ⟪Y x,x⟫ = w^r * ⟪P 1 (T x),T x⟫)
    (hd : ∀ x, ⟪D x,x⟫ = ⟪P w (T x),T x⟫)
    (x : V) : mean w (fun y => ⟪X y,y⟫) (fun y => ⟪Y y,y⟫) x ≤ c w^r * ⟪D x,x⟫ :=
  mean_of_face hw T hs (hp.positive 0 ⟨le_rfl,zero_le_one⟩)
    (hp.positive 1 ⟨zero_le_one,le_rfl⟩) hx hy hd (hp.segment hw) x

end Dar.Boundary
