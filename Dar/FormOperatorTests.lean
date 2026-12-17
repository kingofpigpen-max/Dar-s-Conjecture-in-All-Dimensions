module

public import Dar.FormGreenInner

@[expose] public section

/-!
# Test pairs and the residual Hilbert space

A test consists of forms of degrees one below and one above the
chosen degree. The upper test satisfies the absolute condition, and
the differential of the lower test is an admissible variation. The
last two entries of a test record extensions of the derivatives.
The norm ignores both entries and only sees the open superlevel.
-/

open Module Metric Filter TauCeti Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {H Z : W → ℝ} {t p : ℝ}

abbrev TestData (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (n k : ℕ) [Fact (finrank ℝ W = n+1+1)] :=
  (fields W n k × fields W n (k+2)) × (fields W n (k+1) × fields W n (k+1))

structure IsTest (H Z : W → ℝ) (p t : ℝ) (S : Submodule ℝ (sections W n k))
    (z : TestData W n k) : Prop where
  absolute : z.1.2 ∈ absoluteFields o H Z p t (k+1)
  variation : z.2.1 ∈ S
  lower : HasD o (Z-H) t z.1.1 z.2.1
  upper : HasTrace o (Z-H) (H + p • (Z-H)) t z.1.2 z.2.2

def tests (H Z : W → ℝ) (p t : ℝ) (S : Submodule ℝ (sections W n k)) :
    Submodule ℝ (TestData W n k) where
  carrier := {z | IsTest o H Z p t S z}
  zero_mem' := by
    refine ⟨(absoluteFields o H Z p t (k+1)).zero_mem,S.zero_mem,?_,?_⟩
    · intro u _
      change dMap (k := k) o u 0 = valueMap o u 0
      rw [map_zero,map_zero]
    · intro u _
      change traceMap (k := k+1) o (Z-H) (H + p • (Z-H)) u 0 = valueMap o u 0
      rw [map_zero,map_zero]
  add_mem' := by
    intro z w hz hw
    change IsTest _ _ _ _ _ _ _ at hz hw
    refine ⟨(absoluteFields o H Z p t (k+1)).add_mem hz.absolute hw.absolute,
      S.add_mem hz.variation hw.variation,?_,?_⟩
    · intro u hu
      change dMap o u (z.1.1 + w.1.1) = valueMap (k := k+1) o u (z.2.1 + w.2.1)
      rw [map_add,map_add,hz.lower u hu,hw.lower u hu]
    · intro u hu
      change traceMap o (Z-H) (H + p • (Z-H)) u (z.1.2 + w.1.2) =
        valueMap (k := k+1) o u (z.2.2 + w.2.2)
      rw [map_add,map_add,hz.upper u hu,hw.upper u hu]
  smul_mem' := by
    intro r z hz
    change IsTest _ _ _ _ _ _ _ at hz
    refine ⟨(absoluteFields o H Z p t (k+1)).smul_mem r hz.absolute,
      S.smul_mem r hz.variation,?_,?_⟩
    · intro u hu
      change dMap o u (r • z.1.1) = valueMap (k := k+1) o u (r • z.2.1)
      rw [map_smul,map_smul,hz.lower u hu]
    · intro u hu
      change traceMap o (Z-H) (H + p • (Z-H)) u (r • z.1.2) =
        valueMap (k := k+1) o u (r • z.2.2)
      rw [map_smul,map_smul,hz.upper u hu]

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1) (ht : 0 < t)
  (S : Submodule ℝ (sections W n k))

def testPair (z w : tests o H Z p t S) : ℝ :=
  fieldIntegral o (Z-H) (H + p • (Z-H)) t z.val.1.1 w.val.1.1 +
    fieldIntegral o (Z-H) (H + p • (Z-H)) t z.val.1.2 w.val.1.2

include hH hZ hp ht in
theorem testPair_symm (z w : tests o H Z p t S) :
    testPair o S z w = testPair o S w z := by
  have hf := hH.difference hZ
  have hb := hH.segment hZ hp
  exact congrArg₂ (· + ·) (fieldIntegral_symm o hf hb ht z.val.1.1 w.val.1.1)
    (fieldIntegral_symm o hf hb ht z.val.1.2 w.val.1.2)

include hH hZ hp ht in
theorem testPair_add (z w y : tests o H Z p t S) :
    testPair o S (z+w) y = testPair o S z y + testPair o S w y := by
  simp only [testPair,Submodule.coe_add,Prod.fst_add,Prod.snd_add,
    fieldIntegral_add o (hH.difference hZ) (hH.segment hZ hp) ht]
  ring

@[instance_reducible] def testCore (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) (S : Submodule ℝ (sections W n k)) :
    PreInnerProductSpace.Core ℝ (tests o H Z p t S) where
  inner := testPair o S
  conj_inner_symm z w := by
    rw [RCLike.conj_to_real]
    exact testPair_symm o hH hZ hp ht S w z
  re_inner_nonneg z := by
    simp only [RCLike.re_to_real,testPair]
    exact add_nonneg
      (fieldIntegral_nn o (hH.difference hZ) (hH.segment hZ hp) ht _)
      (fieldIntegral_nn o (hH.difference hZ) (hH.segment hZ hp) ht _)
  add_left := testPair_add o hH hZ hp ht S
  smul_left z w r := by
    simp only [RCLike.conj_to_real,testPair,Submodule.coe_smul_of_tower,
      Prod.smul_fst,Prod.smul_snd,fieldIntegral_smul,mul_add]

def testSpace (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) (S : Submodule ℝ (sections W n k)) :
    EnergySpace (tests o H Z p t S) (fun z => testPair o S z z) :=
  EnergySpace.ofCore (testCore o hH hZ hp ht S) fun _ => rfl

theorem test_inner (z w : tests o H Z p t S) :
    let R := testSpace o hH hZ hp ht S
    ⟪R.embed z,R.embed w⟫ = testPair o S z w := by
  apply EnergySpace.inner_of_add
  simp only [testPair,Submodule.coe_add,Prod.fst_add,Prod.snd_add,
    fieldIntegral_expand o (hH.difference hZ) (hH.segment hZ hp) ht]
  ring

end

end Dar.Forms.Projective.Pole
