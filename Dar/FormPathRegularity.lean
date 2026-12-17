module

public import Dar.FormPathCoordinates

@[expose] public section

/-!
# Joint regularity of the energy in local coordinates

On a fixed hemisphere the Hessian, its inverse and the two
occurrences of the form all depend continuously differentiably
on the parameter and chart point near the closed segment.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {x : X} {M : X → V →L[ℝ] V}

theorem pair_family {φ : X → Form V k} (hM : ContDiffAt ℝ 1 M x)
    (hi : (M x).IsInvertible) (hφ : ContDiffAt ℝ 1 φ x) :
    ContDiffAt ℝ 1 (fun y => weightedPair b (M y) (φ y) (φ y)) x := by
  have hd : ContDiffAt ℝ 1 (fun y => (components b (M y)).det) x := by
    have h : ContDiffAt ℝ 1 (fun y => M y ∘ b) x :=
      contDiffAt_pi.mpr fun i => hM.clm_apply contDiffAt_const
    have he : (fun y => (components b (M y)).det) = chartVolume b ∘ (fun y => M y ∘ b) := by
      funext y
      simp only [Function.comp_apply,chartVolume_pullback,chartVolume_eval,mul_one]
    rw [he]
    exact (chartVolume b).toContinuousMultilinearMap.contDiff.contDiffAt.comp x h
  have hp := ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := V) (F := V) (G := ℝ) (ι := Fin k) 1).contDiffAt.comp x
      (hM.clm_inverse hi)).clm_apply hφ
  let E := (alternatingFormEquiv V k).symm.toLinearMap.toContinuousLinearMap
  have hp' := E.contDiff.contDiffAt.comp x hp
  have hφ' := E.contDiff.contDiffAt.comp x hφ
  simp only [weightedPair,alternatingFormInner_apply]
  exact hd.mul (hp'.inner ℝ hφ')

namespace Pole

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {H Z : W → ℝ} {α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)}

theorem local_energy_smooth (hH : Support H) (hZ : Support Z)
    (hα : IsSmoothForm (𝓡 (n+1)) 2 α) (u : sphere (0 : W) 1) (q : ℝ × Plane n)
    (hp : q.1 ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 1 (localEnergy o H Z α u) q := by
  have hr : ContDiffAt ℝ 1 (fun z : ℝ × Plane n => radius o u z.2) q :=
    ((radius_smooth o u).contDiffAt.of_le (by norm_num)).comp q contDiffAt_snd
  have hf : ContDiffAt ℝ 1 (fun z : ℝ × Plane n => ((Z-H) ∘ lift o u) z.2) q :=
    (((hH.difference hZ).smooth _ (lift_ne o u q.2)).of_le (by norm_num)).comp q
      (((lift_smooth o u).contDiffAt.of_le (by norm_num)).comp q contDiffAt_snd)
  have ha : ContDiffAt ℝ 1 (fun z : ℝ × Plane n => parameterPull (ψ o u) α z.2) q :=
    (((patch o u (Z-H) H).pull_contDiff hα).contDiffAt.of_le (by norm_num)).comp q contDiffAt_snd
  have hm := hessian_family (joint o u hH hZ q)
  have hi := hessian_invertible (lift_pos o u (hH.segment hZ hp) q.2)
  exact (hr.pow _).mul ((hf.pow _).mul
    (pair_family (EuclideanSpace.basisFun (Fin (n+1)) ℝ) hm hi ha))

end Pole

end

end Dar.Forms.Projective
