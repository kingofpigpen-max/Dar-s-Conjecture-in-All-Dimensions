module

public import Dar.PowerGapFactor
public import Dar.PowerGapRange

@[expose] public section

/-!
# Comparison of the contact form in all degrees

Write A for the form of L divided by Q, and B for the difference
between A and the weighted contact form. The two relative powers
are evaluated on the range of the form of K. The upper estimate and
the summand inequality force all the forms to vanish on its kernel.
Thus the normalized estimate also applies to singular forms.
-/

open LinearMap MeasureTheory Set
open scoped RealInnerProductSpace

namespace Dar.PowerGap
open Perturbed Competitor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X A B U : V →ₗ[ℝ] V} {H : V → ℝ}
  {k r n : ℕ} {w ε : ℝ} {K₀ L₀ K L : ConvexBody (E n)}

/-- The comparison hypotheses in degree k with complementary degree r. -/
structure Bounds (w ε : ℝ) (K₀ L₀ K L : ConvexBody (E n)) (k r : ℕ)
    (hX : X.IsPositive) (hA : A.IsPositive) (hB : B.IsPositive)
    (U : V →ₗ[ℝ] V) (H : V → ℝ) : Prop where
  degree : k + r + 1 = n
  diff : ∀ x, ⟪A x,x⟫ - ⟪B x,x⟫ = (2*w-1)*(v K*v L)^w * ⟪U x,x⟫
  summand : ∀ x, volume.real (L : Set (E n)) / prefactor w ε K L * ⟪A x,x⟫ ≤ H x
  lower : ∀ x, (volume.real (L : Set (E n)) / prefactor w ε K L)^w * relative hX hA w x ≤
      c w^r * H x
  upper : ∀ x, H x ≤ (ratio w ε K₀ L₀ K L)⁻¹ * c w^k *
      (volume.real (K : Set (E n)) / prefactor w ε K L)⁻¹ ^ w * relative hX hB (1-w) x

theorem comparison (hX : X.IsPositive) (hA : A.IsPositive) (hB : B.IsPositive)
    (hU : U.IsPositive) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 ≤ ε)
    (hmin : Minimizer w ε K₀ L₀ K L)
    (hb : Bounds w ε K₀ L₀ K L k r hX hA hB U H) (x : V) :
    ⟪U x,x⟫ ≤ factor w ε K₀ L₀ K L * ⟪X x,x⟫ := by
  have hn : 0 < n := by have := hb.degree; omega
  have hQ := div_pos ((pow_pos (v_pos hmin.toNormalized.right) n).trans_eq (v_pow hn _))
    (hmin.toNormalized.prefactor_pos hw hε)
  have hδ : 0 < (2*w-1)*(v K*v L)^w :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos hmin.toNormalized.product_pos _)
  have hk (y : V) (hy : ⟪X y,y⟫ = 0) : ⟪U y,y⟫ = 0 := by
    have hz := (hb.summand y).trans (hb.upper y)
    rw [relative_kernel hX hB _ hy,mul_zero] at hz
    have ha := nonpos_of_mul_nonpos_right hz hQ
    exact le_antisymm (nonpos_of_mul_nonpos_right
      (by linarith only [hb.diff y,ha,hB.inner_nonneg_left y]) hδ) (hU.inner_nonneg_left y)
  have hl (y : Reduced hX) := hb.lower (lift hX y)
  have hu (y : Reduced hX) := hb.upper (lift hX y)
  simp only [relative_lift] at hl hu
  have hres := perturbed (hA.adjoint_conj (lift hX)) (hB.adjoint_conj (lift hX))
    hb.degree hw hw' hε hmin (H := fun y => H (lift hX y))
    (U := fun y => ⟪U (lift hX y),lift hX y⟫) (fun _ => hU.inner_nonneg_left _)
    (fun y => by
      simp only [LinearMap.comp_apply,adjoint_inner_left]
      exact hb.diff (lift hX y)) hl hu (project hX x)
  rw [project_norm,descend hX hU hk (project_lift hX (project hX x))] at hres
  exact hres

/-- A single perturbation threshold works in all degrees and at every
point where the two comparison inequalities hold. -/
theorem eventual_comparison {P : Bodies n} {C₀ : ConvexBody (E n)} (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (pos : Position P K₀ L₀ C₀)
    (hp : (model.data w).Minimizer w n P) {b : ℝ} (hb : 1 < b)
    (hb' : (model.data w).D n ^ (1/(2*w-1)) < b⁻¹) :
    ∃ t : ℝ, 0 < t ∧ ∀ ε ∈ Ioo (0:ℝ) t, ∀ K L : ConvexBody (E n), Minimizer w ε K₀ L₀ K L →
      ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        {X A B U : V →ₗ[ℝ] V} {H : V → ℝ} {k r : ℕ}
        (hX : X.IsPositive) (hA : A.IsPositive) (hB : B.IsPositive),
        U.IsPositive → Bounds w ε K₀ L₀ K L k r hX hA hB U H →
        ∀ x, b * ⟪U x,x⟫ ≤ ⟪X x,x⟫ := by
  obtain ⟨t,ht,hbound⟩ := factor_lt_inv hn hw hw' pos hp hb'
  refine ⟨t,ht,?_⟩
  intro ε hε K L hm V _ _ _ X A B U H k r hX hA hB hU h x
  rw [← le_inv_mul_iff₀ (show 0 < b by linarith)]
  exact (comparison hX hA hB hU hw hw' hε.1.le hm h x).trans
    (mul_le_mul_of_nonneg_right (hbound ε hε K L hm).le (hX.inner_nonneg_left x))

end Dar.PowerGap
