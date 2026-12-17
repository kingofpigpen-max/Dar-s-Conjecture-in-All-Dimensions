module

public import Dar.FormPathEstimate

@[expose] public section

/-!
# Sign of the first variation at an absolute harmonic form

The first equation is closedness on the open superlevel. The
second is the trace equation in one normalized frame at each
point. Together with the absolute boundary condition they give
the sign simultaneously at all parameters for small levels.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {H Z : W → ℝ} {p t : ℝ} {α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)}

def Coclosed (H Z : W → ℝ) (p t : ℝ)
    (α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)) : Prop :=
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  ∀ u, t < onSphere (Z-H) u → ∃ A : Plane n →L[ℝ] Plane n,
    (∀ v w, metric ((Z-H) ∘ lift o u) ((H + p • (Z-H)) ∘ lift o u) 0 (A v) (A w) = ⟪v,w⟫) ∧
    cotrace b (chartFirst b A ((Z-H) ∘ lift o u) (parameterPull (ψ o u) α) 0) = 0

theorem pull_closed (u : sphere (0 : W) 1) (hα : IsSmoothForm (𝓡 (n+1)) 2 α)
    (hd : mextDeriv α u = 0) : extDeriv (parameterPull (ψ o u) α) 0 = 0 := by
  have hψ := (ψ_smooth o u 0).of_le (m := 2) (by norm_num)
  have he := mpullback_mextDeriv_at hψ ((hα.of_le (m := 1) (by norm_num)).contMDiff _)
  rw [mextDeriv_eq_extDeriv] at he
  have hd' : mextDeriv α (ψ o u 0) = 0 := by rw [ψ_zero,hd]
  have hz : mpullback 𝓘(ℝ, Plane n) (𝓡 (n+1)) (ψ o u) (mextDeriv α) 0 = 0 := by
    ext v
    rw [mpullback_apply,hd']
    rfl
  exact he.symm.trans hz

theorem residual_zero (hα : IsSmoothForm (𝓡 (n+1)) 2 α)
    (hd : ∀ u, t < onSphere (Z-H) u → mextDeriv α u = 0)
    (hc : Coclosed o H Z p t α) : Residual o H Z p t α 0 := by
  intro u hu
  obtain ⟨A,ha,hc'⟩ := hc u hu
  refine ⟨A,ha,?_⟩
  have hz := pull_closed o u hα (hd u hu)
  have he : ((extDeriv (parameterPull (ψ o u) α) 0).compContinuousLinearMap A) = 0 := by
    rw [hz]; ext; rfl
  simp only [Pi.zero_apply,Patch.error,patch,chartError,he,hc',square,map_zero,
    add_zero,mul_zero,zero_div]

variable [MeasurableSpace W] [BorelSpace W] [NeZero n]

theorem harmonic_slope (hH : Support H) (hZ : Support Z)
    (hr : ∀ u, onSphere (Z-H) u = 0 → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere (Z-H)) u ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t → ∀ p ∈ Icc (0 : ℝ) 1,
    ∀ α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1),
      IsSmoothForm (𝓡 (n+1)) 2 α → Absolute o H Z p t α →
      (∀ u, t < onSphere (Z-H) u → mextDeriv α u = 0) → Coclosed o H Z p t α →
      IntegrableOn (fun u => deriv (energy o H Z α u) p)
        {u | t < onSphere (Z-H) u} (roundMeasure W n) →
      (∫ u in {u | t < onSphere (Z-H) u}, deriv (energy o H Z α u) p ∂(roundMeasure W n)) ≤ 0 := by
  filter_upwards [good_levels o hH hZ hr] with t ht
  intro ht' p hp α hα ha hd hc hi
  have he := level_estimate o hH hZ hp ht' (ht p hp) hα ha
    (residual_zero o hα hd hc) (integrable_zero _ _ _) hi
  simp only [Pi.zero_apply,integral_zero] at he
  exact nonpos_of_mul_nonpos_right he (by positivity)

end

end Dar.Forms.Projective.Pole
