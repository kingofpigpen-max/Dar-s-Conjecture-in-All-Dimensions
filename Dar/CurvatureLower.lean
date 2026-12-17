module

public import Dar.CurvatureFirst
public import Dar.CurvatureSector

@[expose] public section

/-!
# The remaining lower estimate for sums of parallel bodies

The separate bounds in degree n−2 are imposed on arbitrary densities,
so they express order of the corresponding measures. The lower
estimate is stated independently of the variational problem. It
requires two ball summands and the separate bounds with fixed
positive constants.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary
open Competitor Perturbed

variable {n k : ℕ} [NeZero n] {w ε : ℝ} {K₀ L₀ K L A B : ConvexBody (E n)}
  {s t d : ℝ}

/-- The degree-k curvature density of K with core A. -/
abbrev CurvatureDensity (η : Measure (U n)) (K A : ConvexBody (E n)) (k : ℕ)
    (X : U n → CurvatureOp n k) :=
  Density η (joint K) (fun z => curvature A k z.2) X

/-- In degree n−2 each of the original curvature measures dominates
a positive multiple of the curvature measure of the enlarged sum. -/
def Controls (K L A B : ConvexBody (E n)) (d : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ {η : Measure (U n)} [IsFiniteMeasure η] {X Y H : U n → CurvatureOp n (n-2)},
      CurvatureDensity η K A (n-2) X → CurvatureDensity η L B (n-2) Y →
      CurvatureDensity η (K+L+d • unitBall n) (K+L) (n-2) H →
      ∀ᵐ u ∂η, ∀ x : Blade n (n-2),
        (volume.real (↑(K+L+d • unitBall n) : Set (E n)))⁻¹ * ⟪H u x,x⟫ ≤ a * ⟪X u x,x⟫ ∧
        (volume.real (↑(K+L+d • unitBall n) : Set (E n)))⁻¹ * ⟪H u x,x⟫ ≤ b * ⟪Y u x,x⟫

/-- Lower comparison for a sum in any degree below n−1, with respect
to any finite measure dominating the three normal marginals. -/
def SumLower (n : ℕ) [NeZero n] (w : ℝ) : Prop :=
  ∀ {K L A B : ConvexBody (E n)} {s t d : ℝ},
    (interior (K : Set (E n))).Nonempty → (interior (L : Set (E n))).Nonempty →
    0 < s → K = A+s • unitBall n → 0 < t → L = B+t • unitBall n → 0 < d →
    Controls K L A B d →
    ∀ {η : Measure (U n)} [IsFiniteMeasure η],
      (joint K).map Prod.fst ≪ η → (joint L).map Prod.fst ≪ η →
      (joint (K+L+d • unitBall n)).map Prod.fst ≪ η →
      ∀ {k r : ℕ}, k+r+1 = n → 0 < r →
        ∀ {X Y H : U n → CurvatureOp n k},
          CurvatureDensity η K A k X → CurvatureDensity η L B k Y →
          CurvatureDensity η (K+L+d • unitBall n) (K+L) k H →
          ∀ᵐ u ∂η, ∀ x : Blade n k, ⟪Y u x,x⟫ ≤ ⟪H u x,x⟫ ∧
            GeometricMean.mean w (fun y => ⟪X u y,y⟫) (fun y => ⟪Y u y,y⟫) x ≤
              c w ^ r * ⟪H u x,x⟫

namespace RegularPair
variable (P : RegularPair w ε K₀ L₀)

theorem controls (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε)
    (hs : 0 < s) (he : P.K = A+s • unitBall n)
    (ht : 0 < t) (hf : P.L = B+t • unitBall n) :
    Controls P.K P.L A B (σ ε (P.K+P.L)) := by
  have hn' : 0 < n := by omega
  have ha := P.alpha_pos hw hε.le
  have hk := (pow_pos (v_pos P.minimum.toNormalized.left) n).trans_eq (v_pow hn' _)
  have hl := (pow_pos (v_pos P.minimum.toNormalized.right) n).trans_eq (v_pow hn' _)
  exact ⟨_,_,div_pos ha hk,div_pos ha hl,fun {_} _ {_ _ _} hx hy hh =>
    P.curvature_first hn hw hw' hε hs he ht hf hx hy hh⟩

variable {η : Measure (U n)} [IsFiniteMeasure η] {X Y W H : U n → CurvatureOp n k}

theorem curvature_estimates (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε)
    (hlower : SumLower n w) (hs : 0 < s) (he : P.K = A+s • unitBall n)
    (ht : 0 < t) (hf : P.L = B+t • unitBall n)
    (hK : (joint P.K).map Prod.fst ≪ η) (hL : (joint P.L).map Prod.fst ≪ η)
    (hZ : (joint (Z ε (P.K+P.L))).map Prod.fst ≪ η)
    {r : ℕ} (hkr : k+r+1 = n) (hr : 0 < r)
    (hx : CurvatureDensity η P.K A k X) (hy : CurvatureDensity η P.L B k Y)
    (hu : Density η P.interiorArea (fun z => curvature B k z.2) W)
    (hh : CurvatureDensity η (Z ε (P.K+P.L)) (P.K+P.L) k H) :
    ∀ᵐ u ∂η, u ∈ sectorL P.K P.L P.C →
      GeometricMean.Original w ε K₀ L₀ P.K P.L k r
        (X u).toLinearMap (Y u).toLinearMap (W u).toLinearMap (fun x => ⟪H u x,x⟫) := by
  have hσ : 0 < σ ε (P.K+P.L) := by
    cases n with
    | zero => omega
    | succ j => exact mul_pos (sq_pos_of_pos hε) (width_pos (by omega) P.minimum.toNormalized)
  have hl := hlower ⟨0,P.originK⟩ ⟨0,P.originL⟩ hs he ht hf hσ
    (P.controls hn hw hw' hε hs he ht hf) hK hL hZ hkr hr hx hy hh
  have hup := P.curvature_sector_upper hn hw hw' hε hs he ht hf hL hZ hx hy hu hh
  filter_upwards [hl,hup] with u hl' hh' hu'
  exact ⟨(hh' hu').1,fun x => (hl' x).1,fun x => (hl' x).2,(hh' hu').2⟩

end RegularPair
end Dar.Boundary
