module

public import Dar.FormGreenGlue
public import Dar.FormPathEstimate

@[expose] public section

/-!
# The Green pairing at the pole of a spherical chart

The volume of the chart at the pole is one. Hence the two densities
in the projective formula give the coefficient of the exterior
derivative with respect to the ordinary round volume.
-/

open Module Metric Set Filter TauCeti Bundle MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {F B : W → ℝ} {t : ℝ} {u : sphere (0 : W) 1}
  {β : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k}
  {α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)}
  {Φ : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ n}

def center (α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k)
    (u : sphere (0 : W) 1) : Form (Plane n) k :=
  parameterPull (ψ o u) α 0

def centerD (β : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k)
    (u : sphere (0 : W) 1) : Form (Plane n) (k+1) :=
  extDeriv (parameterPull (ψ o u) β) 0

def centerTrace (F B : W → ℝ) (α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1))
    (u : sphere (0 : W) 1) : Form (Plane n) k :=
  metricTrace (EuclideanSpace.basisFun (Fin (n+1)) ℝ) (F ∘ lift o u) (B ∘ lift o u)
    (parameterPull (ψ o u) α) 0

def centerPair (F B : W → ℝ) (u : sphere (0 : W) 1) (a d : Form (Plane n) k) : ℝ :=
  chartPair (EuclideanSpace.basisFun (Fin (n+1)) ℝ) (F ∘ lift o u) (B ∘ lift o u) a d 0

def greenDensity (F B : W → ℝ) (β : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k)
    (α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)) (u : sphere (0 : W) 1) : ℝ :=
  centerPair o F B u (center o β u) (centerTrace o F B α u) +
  centerPair o F B u (centerD o β u) (center o α u)

omit [FiniteDimensional ℝ W] in
theorem center_regular (hβ : IsSmoothForm (𝓡 (n+1)) 2 β) (u : sphere (0 : W) 1) :
    ContDiff ℝ 2 (parameterPull (ψ o u) β) := by
  have h : ContMDiff 𝓘(ℝ, Plane n) (𝓡 (n+1)) (2+1) (ψ o u) := by
    norm_num
    exact ψ_smooth o u
  exact isSmoothForm_modelSpace_iff.mp (hβ.mpullback h)

theorem center_frame (hF : Defining F) (hB : Support B) (hu : 0 < onSphere F u) :
    ∃ A : Plane n →L[ℝ] Plane n,
      ∀ v w, metric (F ∘ lift o u) (B ∘ lift o u) 0 (A v) (A w) = ⟪v,w⟫ := by
  have h := mem_center o u hF hB hu
  have hd := (chart o u hF hB).support u h
  have hp := (chart o u hF hB).metric_pos h
  simp only [chart,patch,σ_self] at hd hp
  exact exists_normalized (hd.of_le (by norm_num)) hp

def GreenOn (F B : W → ℝ) (t : ℝ) (β : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k)
    (α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1))
    (Φ : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ n) : Prop :=
  ∀ u, t ≤ onSphere F u → parameterPull (ψ o u) Φ =ᶠ[𝓝 0]
    chartGreen (EuclideanSpace.basisFun (Fin (n+1)) ℝ) (F ∘ lift o u) (B ∘ lift o u)
      (parameterPull (ψ o u) β) (parameterPull (ψ o u) α)

include o in
theorem exists_green (hF : Defining F) (hB : Support B) (ht : 0 < t)
    (hβ : IsSmoothForm (𝓡 (n+1)) 2 β) (hα : IsSmoothForm (𝓡 (n+1)) 2 α) :
    ∃ Φ, IsSmoothForm (𝓡 (n+1)) 1 Φ ∧ GreenOn o F B t β α Φ := by
  obtain ⟨Φ,hΦ,he⟩ := Section.glue_green (fun u => chart o u hF hB)
    (hF.onSphere_smooth.of_le (by norm_num)) ht hβ hα
    (fun u hu => ⟨u,mem_center o u hF hB hu⟩) (fun i j => compatible o i hF hB j)
  refine ⟨Φ,hΦ,fun u hu => ?_⟩
  have h := he u u (mem_center o u hF hB (ht.trans_le hu)) hu
  simpa only [Section.flatGreen,chart,patch,σ_self] using h

variable [NeZero n]

theorem green_exterior (hF : Defining F) (hB : Support B) (ht : 0 < t)
    (hβ : IsSmoothForm (𝓡 (n+1)) 2 β) (hα : IsSmoothForm (𝓡 (n+1)) 2 α)
    (hΦ : IsSmoothForm (𝓡 (n+1)) 1 Φ) (he : GreenOn o F B t β α Φ)
    (hu : t ≤ onSphere F u) :
    exteriorCoefficient o.sphereOrientation Φ u = greenDensity o F B β α u := by
  obtain ⟨A,hg⟩ := center_frame o hF hB (ht.trans_le hu)
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have hv : parameterVolume b o.sphereOrientation (ψ o u) 0 = 1 :=
    jacobian_zero o u hF hB
  have h := parameter_exterior b o.sphereOrientation
    ((ψ_smooth o u 0).of_le (by norm_num)) hΦ
  rw [ψ_zero,hv,mul_one,(he u hu).extDeriv_eq] at h
  have hm := mem_center o u hF hB (ht.trans_le hu)
  have hd := (chart o u hF hB).defining u hm
  have hp := (chart o u hF hB).positive u hm
  have hs := (chart o u hF hB).support u hm
  simp only [chart,patch,σ_self] at hd hp hs
  exact h.trans (green_formula b (hd.of_le (by norm_num)) hp.ne' hs hg
    ((center_regular o hβ u).contDiffAt.of_le (by norm_num))
    ((center_regular o hα u).contDiffAt.of_le (by norm_num)))

theorem green_inward (hF : Defining F) (hB : Support B) (ht : 0 < t)
    (he : GreenOn o F B t β α Φ) (hu : onSphere F u = t)
    (hr : mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere F) u ≠ 0)
    (ha : (center o α u).curryLeft
      (levelNormal (B ∘ lift o u) (onSphere F ∘ ψ o u) 0) = 0) :
    0 ≤ inwardCoefficient o.sphereOrientation (onSphere F) Φ u := by
  have hp := ht.trans_le hu.ge
  obtain ⟨A,hg⟩ := center_frame o hF hB hp
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have hv : parameterVolume b o.sphereOrientation (ψ o u) 0 = 1 := jacobian_zero o u hF hB
  have hf := (hF.onSphere_smooth (n := n) (ψ o u 0)).mdifferentiableAt (by norm_num)
  have hx : (F ∘ lift o u) 0 ≠ 0 := by simpa only [Function.comp_apply,lift,map_zero,
    add_zero,onSphere] using hp.ne'
  have hd := regular_center o u hF hr
  have hn := levelNormal_negative (lift_pos o u hB 0) hd
  have h := parameter_inward_nonneg b o.sphereOrientation (φ := Φ)
    ((ψ_smooth o u 0).mdifferentiableAt (by norm_num)) hf (by rw [hv]; norm_num) hn
  rw [← ψ_zero o u]
  apply h
  intro z hz _
  rw [(he _ hu.ge).self_of_nhds,chartGreen_zero b hx hg hd ha hz]

end

end Dar.Forms.Projective.Pole
