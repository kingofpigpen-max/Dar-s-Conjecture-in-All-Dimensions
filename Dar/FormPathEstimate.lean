module

public import Dar.FormPathLevel
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/-!
# Integrated first variation on all sufficiently small superlevels

The density uses an oriented orthonormal tangent frame at the point
of evaluation. Its derivative is taken at a fixed form. The bound
retains both first-order residuals so it can be used for approximate
harmonic representatives.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {H Z : W → ℝ} {p t : ℝ} {α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)}

def energy (H Z : W → ℝ) (α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1))
    (u : sphere (0 : W) 1) (p : ℝ) : ℝ :=
  onSphere (Z-H) u ^ (k+2) * weightedPair (EuclideanSpace.basisFun (Fin (n+1)) ℝ)
    (hessian ((H + p • (Z-H)) ∘ lift o u) 0)
    (parameterPull (ψ o u) α 0) (parameterPull (ψ o u) α 0)

theorem slope_eq (hH : Support H) (hZ : Support Z) (u : sphere (0 : W) 1) :
    deriv (energy o H Z α u) p =
      (patch o u (Z-H) (H + p • (Z-H))).slope o.sphereOrientation α 0 := by
  have hj := jacobian_zero o u (hH.difference hZ) (hH.segment hZ
    (p := 0) (by simp))
  have hje : (patch o u (Z-H) (H + p • (Z-H))).jacobian o.sphereOrientation 0 = 1 := hj
  rw [Patch.slope,hje,div_one]
  have he : deriv (energy o H Z α u) p =
      deriv (fun r => energy o H Z α u (p + r)) 0 := by
    rw [deriv_comp_const_add,add_zero]
  rw [he]
  congr 1
  funext r
  have ha : (H + (p+r) • (Z-H)) ∘ lift o u =
      (H + p • (Z-H)) ∘ lift o u + r • ((Z-H) ∘ lift o u) := by
    rw [add_smul,← add_assoc]
    rfl
  have hx : ((Z-H) ∘ lift o u) 0 = onSphere (Z-H) u := by
    simp only [Function.comp_apply,lift,map_zero,add_zero,onSphere]
  simp only [energy,patch,ha,hx]

/-- The absolute condition is insensitive to the normalization
of the metric normal. -/
def Absolute (H Z : W → ℝ) (p t : ℝ)
    (α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)) : Prop :=
  ∀ (u : sphere (0 : W) 1) (x : Plane n), onSphere (Z-H) (ψ o u x) = t →
    (parameterPull (ψ o u) α x).curryLeft
      (levelNormal ((H + p • (Z-H)) ∘ lift o u) (onSphere (Z-H) ∘ ψ o u) x) = 0

def Residual (H Z : W → ℝ) (p t : ℝ)
    (α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1))
    (R : sphere (0 : W) 1 → ℝ) : Prop :=
  ∀ u, t < onSphere (Z-H) u → ∃ A : Plane n →L[ℝ] Plane n,
    (∀ v w, metric ((Z-H) ∘ lift o u) ((H + p • (Z-H)) ∘ lift o u) 0 (A v) (A w) = ⟪v,w⟫) ∧
    R u = (patch o u (Z-H) (H + p • (Z-H))).error o.sphereOrientation α 0 A

variable [MeasurableSpace W] [BorelSpace W] [NeZero n]

theorem level_estimate (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : 0 < t) (hg : ∀ v, onSphere (Z-H) v = t → GoodLevel o H Z p v)
    (hα : IsSmoothForm (𝓡 (n+1)) 2 α) (ha : Absolute o H Z p t α)
    {R : sphere (0 : W) 1 → ℝ} (he : Residual o H Z p t α R)
    (hR : IntegrableOn R {u | t < onSphere (Z-H) u} (roundMeasure W n))
    (hD : IntegrableOn (fun u => deriv (energy o H Z α u) p)
      {u | t < onSphere (Z-H) u} (roundMeasure W n)) :
    (k+1 : ℝ) * (∫ u in {u | t < onSphere (Z-H) u},
      deriv (energy o H Z α u) p ∂(roundMeasure W n)) ≤
      ∫ u in {u | t < onSphere (Z-H) u}, R u ∂(roundMeasure W n) := by
  have hd := hH.difference hZ
  have hs := hH.segment hZ hp
  refine sphere_estimate_sections o (fun u => chart o u hd hs) hd.onSphere_smooth ht hα
    (fun u hu => ⟨u,mem_center o u hd hs hu⟩) (fun i j => compatible o i hd hs j)
    (fun i _ _ => (radial o i hd hs).jacobian_pos _) hD hR ?_ ?_
  · intro u hu
    obtain ⟨A,hA,hr⟩ := he u hu
    refine ⟨u,A,mem_center o u hd hs (ht.trans hu),?_⟩
    change (∀ v w, metric _ _ (σ o u u) (A v) (A w) = _) ∧
      _ = Patch.slope _ _ _ (σ o u u) ∧ _ = Patch.error _ _ _ (σ o u u) A
    rw [σ_self]
    exact ⟨hA,slope_eq o hH hZ u,hr⟩
  · intro v hv
    obtain ⟨u,hu,hr,hp'⟩ := hg v hv
    refine ⟨u,⟨by change 0 < onSphere (Z-H) v; rwa [hv],hu⟩,hr,hp',?_⟩
    refine Eventually.of_forall fun y hy => ha u y ?_
    change onSphere (Z-H) (ψ o u y) = onSphere (Z-H) (ψ o u (σ o u v)) at hy
    rwa [ψ_σ o u hu,hv] at hy

end

end Dar.Forms.Projective.Pole
