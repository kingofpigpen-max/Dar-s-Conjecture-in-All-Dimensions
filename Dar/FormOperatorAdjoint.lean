module

public import Dar.FormOperatorDomain

@[expose] public section

/-!
# The adjoint on test pairs

Two applications of Green's identity give the formal adjoint of the
pair of equations. On a closed form only the admissible exact
variation survives. No boundary condition on that closed form is
needed.
-/

open Module Metric Filter TauCeti Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [Fact (finrank ℝ W = n+1+1)]
  [NeZero n] (o : Orientation ℝ W (Fin (n+1+1))) {H Z : W → ℝ} {t p : ℝ}
  (S : Submodule ℝ (sections W n k)) (hH : Support H) (hZ : Support Z)
  (hp : p ∈ Icc (0 : ℝ) 1) (ht : 0 < t)
  (hg : ∀ u, onSphere (Z-H) u = t → GoodLevel o H Z p u)

include hH hZ hp ht hg in
theorem testPair_parts {a : fields W n (k+1)} {z : tests o H Z p t S}
    (hz : (a,z) ∈ domain o S H Z p t) (y : tests o H Z p t S) :
    testPair o S z y =
      -(fieldIntegral o (Z-H) (H + p • (Z-H)) t a y.val.2.1) -
        fieldIntegral o (Z-H) (H + p • (Z-H)) t a y.val.2.2 := by
  have hy : IsTest o H Z p t S y.val := y.prop
  have hl := fieldIntegral_green o ht hH hZ hp hg hz.1 hz.2.1 hy.lower
  have hu := fieldIntegral_green o ht hH hZ hp hg hy.absolute hy.upper hz.2.2
  have hf := hH.difference hZ
  have hb := hH.segment hZ hp
  have he := (fieldIntegral_symm o hf hb ht z.val.1.1 y.val.1.1).trans
    (eq_neg_of_add_eq_zero_left hl)
  have he' := congrArg Neg.neg (fieldIntegral_symm o hf hb ht y.val.2.1 a)
  exact congrArg₂ (· + ·) (he.trans he') (eq_neg_of_add_eq_zero_right hu)

private theorem inner_neg_sub {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z : V} {c d : ℝ} (hc : ⟪x,y⟫ = c) (hd : ⟪x,z⟫ = d) :
    ⟪x,-y-z⟫ = -c-d := by rw [inner_sub_right,inner_neg_right,hc,hd]

private theorem inner_drop {V A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup A] [Module ℝ A] (L : A →ₗ[ℝ] V) (x y z : A) (hz : ⟪L x,L z⟫ = 0) :
    ⟪L x,-L y-L z⟫ = ⟪L x,L (-y)⟫ := by rw [inner_sub_right,hz,sub_zero,map_neg]

include hg in
theorem operator_parts {a : fields W n (k+1)} {z : tests o H Z p t S}
    (hz : (a,z) ∈ domain o S H Z p t) (y : tests o H Z p t S) :
    let X := integralSpace o k hH hZ hp ht
    let R := testSpace o hH hZ hp ht S
    ⟪R.embed z,R.embed y⟫ = ⟪X.embed a,-X.embed y.val.2.1 - X.embed y.val.2.2⟫ := by
  exact (test_inner o hH hZ hp ht S z y).trans
    ((testPair_parts o S hH hZ hp ht hg hz y).trans
      (inner_neg_sub (fieldIntegral_inner o ht hH hZ hp a y.val.2.1)
        (fieldIntegral_inner o ht hH hZ hp a y.val.2.2)).symm)

include hg in
theorem operator_closed {a : fields W n (k+1)}
    (hc : HasD o (Z-H) t a 0) (y : tests o H Z p t S) :
    let X := integralSpace o k hH hZ hp ht
    ⟪X.embed a,-X.embed y.val.2.1 - X.embed y.val.2.2⟫ =
      ⟪X.embed a,X.embed (-y.val.2.1)⟫ := by
  have hy : IsTest o H Z p t S y.val := y.prop
  have hu := fieldIntegral_green o ht hH hZ hp hg hy.absolute hy.upper hc
  have hz : fieldIntegral o (Z-H) (H + p • (Z-H)) t (0 : fields W n (k+2)) y.val.1.2 = 0 := by
    have he := fieldIntegral_smul (F := Z-H) (B := H + p • (Z-H)) (t := t)
      o 0 y.val.1.2 y.val.1.2
    rwa [zero_smul,zero_mul] at he
  have hn : fieldIntegral o (Z-H) (H + p • (Z-H)) t a y.val.2.2 = 0 :=
    (eq_neg_of_add_eq_zero_left hu).trans (by rw [hz,neg_zero])
  exact inner_drop (integralSpace o k hH hZ hp ht).embed a y.val.2.1 y.val.2.2
    ((fieldIntegral_inner o ht hH hZ hp a y.val.2.2).trans hn)

end

end Dar.Forms.Projective.Pole
