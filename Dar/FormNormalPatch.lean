module

public import Dar.FormPatchEstimate
public import Dar.FormPieceWeight
public import Dar.FormOperatorNormal

@[expose] public section

/-!
# The commutator to be checked on each chart

Only the derivative data of the comparison tests enter this
estimate. The chart contribution is given explicitly by the
weighted pullback, reflection, convolution, and insertion.
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [Fact (finrank ℝ W = n+1+1)]
  {o : Orientation ℝ W (Fin (n+1+1))} {H Z : W → ℝ} {t p : ℝ} {e : Plane n}
  {A : Opens (RadialSphere W)} (U : ChartCover o (Z-H) (H + p • (Z-H)) t e)
  (hH : Support H) (hZ : Support Z) (hs : SmoothAway H) (hz : SmoothAway Z)
  (ht : 0 < t) (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A) (hp : p ∈ Icc (0 : ℝ) 1)
  (φ : ContDiffBump (0 : Plane n))

def negativePair {A B G : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup G] [Module ℝ G] (L : A →ₗ[ℝ] G) (S : Submodule ℝ (B × (A × A))) :
    S →ₗ[ℝ] G where
  toFun z := -L z.val.2.1 - L z.val.2.2
  map_add' z w := by
    change -L (z.val.2.1+w.val.2.1) - L (z.val.2.2+w.val.2.2) = _
    rw [map_add,map_add]
    abel
  map_smul' c z := by
    change -L (c • z.val.2.1) - L (c • z.val.2.2) = _
    rw [map_smul,map_smul,RingHom.id_apply,smul_sub,smul_neg]

def testAdjoint (o : Orientation ℝ W (Fin (n+1+1))) (k : ℕ) :
    tests o H Z p t (exactCutoffs (n := n) k hH hZ ht hA) →ₗ[ℝ]
      (integralSpace o k hH hZ hp ht).Space :=
  negativePair (A := fields W n (k+1)) (integralSpace o k hH hZ hp ht).embed
    (tests o H Z p t (exactCutoffs (n := n) k hH hZ ht hA))

namespace ChartCover

def patch (i : U.family) (k : ℕ) (r : ℝ) (hr : 0 < r)
    (a : sections W n k) : sections W n k :=
  i.val.piece φ hr (i.val.readField (k+1) (U.weight i (k+1) a))

def Estimate (k : ℕ) (i : U.family) : Prop :=
  (integralSpace o k hH hZ hp ht).PatchEstimate
    (testSpace o hH hZ hp ht (exactCutoffs (n := n) k hH hZ ht hA))
    (testAdjoint hH hZ ht hA hp o k) (U.patch φ i k)

end ChartCover

end

end Dar.Forms.Projective.Pole
