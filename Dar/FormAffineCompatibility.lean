module

public import Dar.FormRadialLift

@[expose] public section

/-!
# Compatibility of homogeneous coordinates

The Jacobian ratio of two radial parametrizations gives the
transition determinant. Pulling the same two functions to both
affine sections by degree-one homogeneity supplies the remaining
conditions for gluing the flux.
-/

open TauCeti Module Metric Bundle Filter
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {D J : SphereSection W n} {u : sphere (0 : W) 1}

theorem parameterJacobian_transition (o : Orientation ℝ W (Fin (n+1+1)))
    (hb : D.P.b = J.P.b) (hd : u ∈ D.U) (hj : u ∈ J.U) :
    D.P.jacobian o.sphereOrientation (D.σ u) =
      (components D.P.b (fderiv ℝ (J.σ ∘ D.P.ψ) (D.σ u))).det *
        J.P.jacobian o.sphereOrientation ((J.σ ∘ D.P.ψ) (D.σ u)) := by
  let γ := riemannianVolumeForm o.sphereOrientation
  have ht := (D.pull_transition J hj hd γ).self_of_nhds
  dsimp only at ht
  rw [top_pullback D.P.b] at ht
  have he := DFunLike.congr_fun ht (D.P.b : Fin (n+1) → EuclideanSpace ℝ (Fin (n+1)))
  rw [ContinuousAlternatingMap.smul_apply,smul_eq_mul, hb] at he
  unfold parameterPull at he
  erw [mpullback_apply,mpullback_apply] at he
  unfold Patch.jacobian
  rw [hb]
  exact he

namespace RadialLift

variable (A : RadialLift o D) (B : RadialLift o J)
  {f h : sphere (0 : W) 1 → ℝ}

theorem transition_det (hb : D.P.b = J.P.b) (hd : u ∈ D.U) (hj : u ∈ J.U) :
    (components D.P.b (fderiv ℝ (J.σ ∘ D.P.ψ) (D.σ u))).det =
      (A.ratio B (D.σ u) ^ (n+2))⁻¹ := by
  have he := parameterJacobian_transition o hb hd hj
  rw [A.jacobian,B.jacobian] at he
  apply mul_right_cancel₀ (inv_ne_zero (pow_ne_zero (n+2)
    (B.positive ((J.σ ∘ D.P.ψ) (D.σ u))).ne'))
  rw [← he,ratio,div_pow,inv_div]
  have ha := (A.positive (D.σ u)).ne'
  have hb' := (B.positive ((J.σ ∘ D.P.ψ) (D.σ u))).ne'
  field_simp

def Homogeneous (f h : sphere (0 : W) 1 → ℝ) : Prop :=
  ∀ x, D.P.ψ x ∈ D.U →
    D.P.F x = A.radius x * f (D.P.ψ x) ∧ D.P.B x = A.radius x * h (D.P.ψ x)

theorem compatible (hb : D.P.b = J.P.b) (ha : A.Homogeneous f h) (hc : B.Homogeneous f h)
    (hd : u ∈ D.U) (hj : u ∈ J.U) : D.Compatible J u := by
  have hd' : D.P.ψ (D.σ u) ∈ D.U := by rw [D.right _ hd]; exact hd
  have hj' : D.P.ψ (D.σ u) ∈ J.U := by rw [D.right _ hd]; exact hj
  refine ⟨hb,A.ratio B,A.fractional B hj',A.transition_det B hb hd hj,?_⟩
  have hm : ∀ᶠ y in 𝓝 (D.σ u), D.P.ψ y ∈ D.U ∧ D.P.ψ y ∈ J.U :=
    (D.P.smooth (D.σ u)).continuousAt.eventually
      ((D.isOpen.inter J.isOpen).eventually_mem ⟨hd',hj'⟩)
  constructor
  · filter_upwards [hm] with y hy
    have hjy := J.right _ hy.2
    have hjm : J.P.ψ (J.σ (D.P.ψ y)) ∈ J.U := hjy.symm ▸ hy.2
    change D.P.F y = A.ratio B y * J.P.F (J.σ (D.P.ψ y))
    rw [ratio,Function.comp_apply,(ha y hy.1).1,(hc _ hjm).1,hjy,← mul_assoc,
      div_mul_cancel₀ _ (B.positive _).ne']
  · filter_upwards [hm] with y hy
    have hjy := J.right _ hy.2
    have hjm : J.P.ψ (J.σ (D.P.ψ y)) ∈ J.U := hjy.symm ▸ hy.2
    change D.P.B y = A.ratio B y * J.P.B (J.σ (D.P.ψ y))
    rw [ratio,Function.comp_apply,(ha y hy.1).2,(hc _ hjm).2,hjy,← mul_assoc,
      div_mul_cancel₀ _ (B.positive _).ne']

end RadialLift

end

end Dar.Forms.Projective
