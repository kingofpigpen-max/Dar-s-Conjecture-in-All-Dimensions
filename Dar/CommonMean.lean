module

public import Dar.ParallelOrder
public import Dar.MutualSummands

@[expose] public section

/-!
# The lower curvature estimate reduced to mutually comparable summands

The geometric mean is needed only for the unmodified sum of two
bodies, each of which has a positive multiple of the other as a summand.
The degree n−2 bounds give this summand property. Addition of a ball
and comparison with the second summand are independent of the mean.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Dar.Boundary
open Competitor

variable {n k : ℕ} [NeZero n] {K L A B Z : ConvexBody (E n)} {s t d : ℝ}
open Perturbed

omit [NeZero n] in
theorem HasPart.of_add_left (h : HasPart (L+Z) K) : HasPart L K := by
  obtain ⟨a,ha,Y,he⟩ := h
  refine ⟨a,ha,Y+a • Z,?_⟩
  have hs : a • (L+Z) = a • L+a • Z := by
    apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
    intro u
    simp only [innerSupportFun_smul ha.le,innerSupportFun_add,mul_add]
  rw [he,hs,add_right_comm,add_assoc]

omit [NeZero n] in
theorem HasPart.of_add_right (h : HasPart (Z+L) K) : HasPart L K := by
  rw [add_comm] at h
  exact h.of_add_left

theorem Controls.mutual (h : Controls K L A B d) (hn : 2 ≤ n)
    (hi : (interior (K : Set (E n))).Nonempty) (hj : (interior (L : Set (E n))).Nonempty)
    (hs : 0 < s) (he : K = A+s • unitBall n) (ht : 0 < t) (hf : L = B+t • unitBall n)
    (hd : 0 < d) : HasPart L K ∧ HasPart K L := by
  obtain ⟨hK,hL⟩ := h.parts hn hi hj hs he ht hf hd
  exact ⟨hK.of_add_left.of_add_right,hL.of_add_left.of_add_left⟩

/-- The geometric mean comparison on a common cone of summands. -/
def CommonMean (n : ℕ) [NeZero n] (w : ℝ) : Prop :=
  ∀ {K L A B : ConvexBody (E n)} {s t : ℝ},
    (interior (K : Set (E n))).Nonempty → (interior (L : Set (E n))).Nonempty →
    0 < s → K = A+s • unitBall n → 0 < t → L = B+t • unitBall n →
    HasPart L K → HasPart K L →
    ∀ {η : Measure (U n)} [IsFiniteMeasure η],
      (joint K).map Prod.fst ≪ η → (joint L).map Prod.fst ≪ η →
      (joint (K+L)).map Prod.fst ≪ η →
      ∀ {k r : ℕ}, k+r+1 = n → 0 < r →
        ∀ {X Y D : U n → CurvatureOp n k},
          CurvatureDensity η K A k X → CurvatureDensity η L B k Y →
          CurvatureDensity η (K+L) (A+L) k D →
          ∀ᵐ u ∂η, ∀ x : Blade n k,
            GeometricMean.mean w (fun y => ⟪X u y,y⟫) (fun y => ⟪Y u y,y⟫) x ≤
              c w ^ r * ⟪D u x,x⟫

theorem CommonMean.lower {w : ℝ} (h : CommonMean n w) (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) : SumLower n w := by
  intro K L A B s t d hi hj hs he ht hf hd hc η _ hK hL hZ k r hkr hr X Y H hx hy hh
  have hk : k ≤ n := by omega
  have hY := summand_order hn hk hi hj ht hf hd hL hZ hy hh
  obtain ⟨h₁,h₂⟩ := hc.mutual hn hi hj hs he ht hf hd
  have hiD := Ellipsoid.full_add hi L
  have heD : K+L = (A+L)+s • unitBall n := by rw [he,add_right_comm]
  have ha := (Measure.absolutelyContinuous_of_le (joint_mono hn hiD _)).trans hZ
  let : Nonempty (U n × E n) := ⟨(normal K 0,0)⟩
  have := joint_finite hn hiD
  have hm : Integrable (fun z => curvature (A+L) k z.2) (joint (K+L)) := by
    rw [heD] at hiD ⊢
    exact integrable_curvature_joint hn hs hiD k
  obtain ⟨D,hD⟩ := Over.exists_density (W := CurvatureOp n k) measurable_fst ha hm
  have hd' := parallel_order hn hk hiD hs heD hd hZ hD hh
  have hb := h hi hj hs he ht hf h₁ h₂ hK hL ha hkr hr hx hy hD
  filter_upwards [hY,hd',hb] with u h' hd'' hb' x
  exact ⟨h' x,(hb' x).trans (mul_le_mul_of_nonneg_left (hd'' x)
    (pow_nonneg (c_pos hw hw').le _))⟩

end Dar.Boundary
