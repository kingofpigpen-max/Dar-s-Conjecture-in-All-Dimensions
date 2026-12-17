module

public import Dar.EllipsoidDensity

@[expose] public section

/-!
# Mixed area comparison for all ellipsoids of positive volume

The constants in the comparison come from degree n−2 alone. They
depend on the original pair and the enlargement, and are independent
of the eccentricity of the test ellipsoid.
-/

open MeasureTheory Metric Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary.Ellipsoid
open Competitor ContinuousLinearMap

variable {n : ℕ} {T : E n →L[ℝ] E n} {u : U n} {x y : E n}


variable [NeZero n] {K L A B Z : ConvexBody (E n)} {s t d a b : ℝ}

/-- Comparison of the linear mixed area coefficients. -/
def TestOrder (a : ℝ) (Z K : ConvexBody (E n)) : Prop :=
  ∀ T : E n →L[ℝ] E n, Function.Injective T → ∀ f : U n → ℝ,
    Continuous f → (∀ u, 0 ≤ f u) →
    a * mixed Z (body T) f ⟨n-2,by omega⟩ ≤ mixed K (body T) f ⟨n-2,by omega⟩

theorem testOrder_of_density (hn : 2 ≤ n)
    (hi : (0 : E n) ∈ interior (K : Set (E n))) (hj : (0 : E n) ∈ interior (Z : Set (E n)))
    (hs : 0 < s) (he : K = A+s • unitBall n) (ht : 0 < t) (hf : Z = B+t • unitBall n)
    {η : Measure (U n)} [IsFiniteMeasure η] {X H : U n → CurvatureOp n (n-2)}
    (hK : (joint K).map Prod.fst ≪ η) (hZ : (joint Z).map Prod.fst ≪ η)
    (hx : CurvatureDensity η K A (n-2) X) (hh : CurvatureDensity η Z B (n-2) H)
    (hb : 0 < b) (h : ∀ᵐ u ∂η, ∀ x, a * ⟪H u x,x⟫ ≤ b * ⟪X u x,x⟫) :
    TestOrder (a/b) Z K := by
  intro T hT f hu hv
  obtain ⟨iX,eX⟩ := over_coefficient hn ⟨0,hi⟩ hs he hT hu hK hx
  obtain ⟨iH,eH⟩ := over_coefficient hn ⟨0,hj⟩ ht hf hT hu hZ hh
  rw [mixed_eq_coefficient hn hj ht hf hT hu,mixed_eq_coefficient hn hi hs he hT hu]
  dsimp only
  rw [← eX,← eH,div_mul_eq_mul_div,div_le_iff₀ hb,mul_comm _ b,
    ← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae (iH.const_mul a) (iX.const_mul b)
  filter_upwards [h] with u ho
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pair_mono (test_positive hT u _) ho) (hv u)

theorem testOrder_of_controls (hn : 2 ≤ n)
    (hi : (0 : E n) ∈ interior (K : Set (E n))) (hj : (0 : E n) ∈ interior (L : Set (E n)))
    (hs : 0 < s) (he : K = A+s • unitBall n) (ht : 0 < t) (hf : L = B+t • unitBall n)
    (hd : 0 < d) (h : Controls K L A B d) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ TestOrder a (K+L+d • unitBall n) K ∧
      TestOrder b (K+L+d • unitBall n) L := by
  let Z := K+L+d • unitBall n
  have hz : (0 : E n) ∈ interior (Z : Set (E n)) := by
    apply interior_mono (s := (K : Set (E n))) _ hi
    intro x hx
    apply parallel_subset
    change x ∈ (↑(K+L) : Set (E n))
    rw [coe_add]
    exact ⟨x,hx,0,interior_subset hj,add_zero _⟩
  have hv := (pow_pos (Perturbed.v_pos (K := Z) ⟨0,hz⟩) n).trans_eq
    (Perturbed.v_pow (show 0 < n by omega) _)
  let : Nonempty (U n × E n) := ⟨(normal K 0,0)⟩
  have := joint_finite hn ⟨0,hi⟩
  have := joint_finite hn ⟨0,hj⟩
  have := joint_finite hn ⟨0,hz⟩
  let η := (joint K).map Prod.fst + (joint L).map Prod.fst + (joint Z).map Prod.fst
  have hK : (joint K).map Prod.fst ≪ η :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_right (Measure.le_add_right le_rfl))
  have hL : (joint L).map Prod.fst ≪ η :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_right (Measure.le_add_left le_rfl))
  have hZ : (joint Z).map Prod.fst ≪ η :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hA : Integrable (fun z => curvature A (n-2) z.2) (joint K) := by
    rw [he] at hi ⊢
    exact integrable_curvature_joint hn hs ⟨0,hi⟩ _
  have hB : Integrable (fun z => curvature B (n-2) z.2) (joint L) := by
    rw [hf] at hj ⊢
    exact integrable_curvature_joint hn ht ⟨0,hj⟩ _
  obtain ⟨X,hx⟩ := Over.exists_density (W := CurvatureOp n (n-2)) measurable_fst hK hA
  obtain ⟨Y,hy⟩ := Over.exists_density (W := CurvatureOp n (n-2)) measurable_fst hL hB
  obtain ⟨H,hh⟩ := Over.exists_density (W := CurvatureOp n (n-2)) measurable_fst hZ
    (integrable_curvature_joint hn hd ⟨0,hz⟩ (n-2))
  obtain ⟨a,b,ha,hb,hc⟩ := h
  have ho := hc hx hy hh
  exact ⟨_,_,div_pos (inv_pos.mpr hv) ha,div_pos (inv_pos.mpr hv) hb,
    testOrder_of_density hn hi hz hs he hd rfl hK hZ hx hh ha
      (ho.mono fun _ h' x => (h' x).1),
    testOrder_of_density hn hj hz ht hf hd rfl hL hZ hy hh hb
      (ho.mono fun _ h' x => (h' x).2)⟩

end Dar.Boundary.Ellipsoid
