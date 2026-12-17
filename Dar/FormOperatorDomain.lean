module

public import Dar.FormOperatorTests

@[expose] public section

/-!
# The domain of the spherical first-order operator

Both components of the image are read in the tangent coordinates
at the pole. The graph consists of smooth sections satisfying the
absolute boundary condition whose two derivatives admit test
representatives on the level. The integral of the pointwise error
is exactly the square of the residual norm.
-/

open Module Metric Filter TauCeti Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {H Z : W → ℝ} {t p : ℝ} (S : Submodule ℝ (sections W n k))

set_option maxHeartbeats 900000 in
def domain (S : Submodule ℝ (sections W n k)) (H Z : W → ℝ) (p t : ℝ) :
    Submodule ℝ (fields W n (k+1) × tests o H Z p t S) where
  carrier := {z | z.1 ∈ absoluteFields o H Z p t k ∧
    HasTrace o (Z-H) (H + p • (Z-H)) t z.1 z.2.val.1.1 ∧
    HasD o (Z-H) t z.1 z.2.val.1.2}
  zero_mem' := by
    refine ⟨(absoluteFields o H Z p t k).zero_mem,?_,?_⟩
    · intro u _
      change traceMap (k := k) o (Z-H) (H + p • (Z-H)) u 0 = valueMap o u 0
      rw [map_zero,map_zero]
    · intro u _
      change dMap (k := k+1) o u 0 = valueMap o u 0
      rw [map_zero,map_zero]
  add_mem' := by
    rintro z w ⟨ha,hb,hc⟩ ⟨hd,he,hf⟩
    refine ⟨(absoluteFields o H Z p t k).add_mem ha hd,?_,?_⟩
    · intro u hu
      change traceMap o (Z-H) (H + p • (Z-H)) u (z.1+w.1) =
        valueMap o u (z.2.val.1.1 + w.2.val.1.1)
      rw [map_add,map_add]
      exact congrArg₂ (· + ·) (hb u hu) (he u hu)
    · intro u hu
      change dMap o u (z.1+w.1) = valueMap o u (z.2.val.1.2 + w.2.val.1.2)
      rw [map_add,map_add]
      exact congrArg₂ (· + ·) (hc u hu) (hf u hu)
  smul_mem' := by
    rintro r z ⟨ha,hb,hc⟩
    refine ⟨(absoluteFields o H Z p t k).smul_mem r ha,?_,?_⟩
    · intro u hu
      change traceMap o (Z-H) (H + p • (Z-H)) u (r • z.1) =
        valueMap o u (r • z.2.val.1.1)
      rw [map_smul,map_smul]
      exact congrArg (r • ·) (hb u hu)
    · intro u hu
      change dMap o u (r • z.1) = valueMap o u (r • z.2.val.1.2)
      rw [map_smul,map_smul]
      exact congrArg (r • ·) (hc u hu)

def testError (z : tests o H Z p t S) (u : sphere (0 : W) 1) : ℝ :=
  fieldPair o (Z-H) (H + p • (Z-H)) z.val.1.1.val z.val.1.1.val u +
    fieldPair o (Z-H) (H + p • (Z-H)) z.val.1.2.val z.val.1.2.val u

variable [FiniteDimensional ℝ W] (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
  (ht : 0 < t)

include hH hZ hp ht in
theorem domain_error {a : fields W n (k+1)} {z : tests o H Z p t S}
    (hz : (a,z) ∈ domain o S H Z p t) :
    Residual o H Z p t a.val (testError o S z) := by
  intro u hu
  obtain ⟨A,hg⟩ := center_frame o (hH.difference hZ) (hH.segment hZ hp) (ht.trans hu)
  refine ⟨A,hg,?_⟩
  rw [Patch.error,jacobian_zero o u (hH.difference hZ) (hH.segment hZ hp),div_one]
  let F := Z-H
  let B := H + p • (Z-H)
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  change centerPair o F B u (valueMap o u z.val.1.1) (valueMap o u z.val.1.1) +
    centerPair o F B u (valueMap o u z.val.1.2) (valueMap o u z.val.1.2) =
      chartWeight b (F ∘ lift o u) (B ∘ lift o u) 0 *
        chartError b A (F ∘ lift o u) (parameterPull (ψ o u) a.val) 0
  have ht' : HasTrace o F B t a z.val.1.1 := hz.2.1
  have hd : HasD o F t a z.val.1.2 := hz.2.2
  rw [← ht' u hu,← hd u hu,chartError_eq b hg,add_comm]
  rfl

variable [MeasurableSpace W] [BorelSpace W]

include hH hZ hp ht in
theorem testError_integrable (z : tests o H Z p t S) :
    IntegrableOn (testError o S z) {u | t < onSphere (Z-H) u} (roundMeasure W n) := by
  have hf := hH.difference hZ
  have hb := hH.segment hZ hp
  exact (fieldPair_integrable o hf hb ht z.val.1.1.prop z.val.1.1.prop).add
    (fieldPair_integrable o hf hb ht z.val.1.2.prop z.val.1.2.prop)

theorem testError_eq (z : tests o H Z p t S) :
    (∫ u in {u | t < onSphere (Z-H) u}, testError o S z u ∂(roundMeasure W n)) =
      ‖(testSpace o hH hZ hp ht S).embed z‖^2 := by
  have hf := hH.difference hZ
  have hb := hH.segment hZ hp
  rw [EnergySpace.action]
  exact integral_add (fieldPair_integrable o hf hb ht z.val.1.1.prop z.val.1.1.prop)
    (fieldPair_integrable o hf hb ht z.val.1.2.prop z.val.1.2.prop)

end

end Dar.Forms.Projective.Pole
