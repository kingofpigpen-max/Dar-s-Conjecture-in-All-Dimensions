module

public import Dar.WedgeMeans
public import Dar.RollingCost
public import PaperLib.InformationTheory.Entropy.Stability.SupportLemma

@[expose] public section

/-!
# Barycenters of curvature operators on a face

For one normal u we record the position and an upper bound on the
exterior power of an attainable cost. These data form a convex set.
Finite-dimensional integration gives membership of the barycenter
even when the set is not closed.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 700000
open Competitor

variable {n k : ℕ} {K L Y : ConvexBody (E n)} {u : U n} {x y : E n} {s t σ : ℝ}


abbrev Blade (n k : ℕ) := ↥(⋀[ℝ]^k (E n))
abbrev CurvatureOp (n k : ℕ) := Blade n k →L[ℝ] Blade n k

noncomputable def curvature (Y : ConvexBody (E n)) (k : ℕ) (x : E n) : CurvatureOp n k :=
  (exteriorPower.map k (shape Y x).toLinearMap).toContinuousLinearMap

def costs (K : ConvexBody (E n)) (u : U n) (k : ℕ) : Set (E n × CurvatureOp n k) :=
  {p | ∃ M : E n →ₗ[ℝ] E n, M.IsPositive ∧ ArcCost K u p.1 M ∧
    ∀ v, Wedge.value k M v ≤ ⟪p.2 v,v⟫}

theorem costs_convex (K : ConvexBody (E n)) (u : U n) (k : ℕ) :
    Convex ℝ (costs K u k) := by
  refine (convex_iff_forall_pos (𝕜 := ℝ) (s := costs K u k)).mpr ?_
  intro p hp q hq a b ha hb hab
  obtain ⟨A,hA,hx,h₁⟩ := hp
  obtain ⟨B,hB,hy,h₂⟩ := hq
  obtain ⟨M,hM,hatt,hbnd⟩ := Wedge.mixture ha hb hab hA hB
  refine ⟨M,hM,hx.binary_same hy ha hb hab hatt,fun v => ?_⟩
  change _ ≤ ⟪a • p.2 v + b • q.2 v,v⟫
  erw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  exact (hbnd k v).trans (add_le_add (mul_le_mul_of_nonneg_left (h₁ v) ha.le)
    (mul_le_mul_of_nonneg_left (h₂ v) hb.le))

theorem curvature_mem (hs : 0 < s) (hx : (u,x) ∈ bundle (Y+s • unitBall n))
    (hd : DifferentiableAt ℝ (gauss Y) x) (k : ℕ) :
    (x,curvature Y k x) ∈ costs (Y+s • unitBall n) u k := by
  have h₀ : 0 < coreDist Y x := by rw [coreDist_eq hs.le hx]; exact hs
  exact ⟨_,(shape_positive h₀ hd).toLinearMap,arcCost_shape hs hx hd,fun _ => le_rfl⟩

private theorem pair_barycenter {V W Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {z : Ω → V} {F : Ω → W}
    {S : Set (V × W)} (hc : Convex ℝ S) (hz : Integrable z μ) (hF : Integrable F μ)
    (h : ∀ᵐ i ∂μ, (z i,F i) ∈ S) : (∫ i, z i ∂μ, ∫ i, F i ∂μ) ∈ S := by
  have hm := PaperLib.InformationTheory.integral_mem_convexHull_of_mem (hz.prodMk hF) h
  rw [hc.convexHull_eq,integral_pair hz hF] at hm
  exact hm

theorem costs_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {z : Ω → E n} {F : Ω → CurvatureOp n k}
    (hz : Integrable z μ) (hF : Integrable F μ)
    (h : ∀ᵐ i ∂μ, (z i,F i) ∈ costs K u k) :
    (∫ i, z i ∂μ, ∫ i, F i ∂μ) ∈ costs K u k := by
  exact pair_barycenter (costs_convex K u k) hz hF h

theorem curvature_le {F : CurvatureOp n k} (hs : 0 < s)
    (hx : (u,x) ∈ bundle (Y+s • unitBall n)) (hd : DifferentiableAt ℝ (gauss Y) x)
    (hf : (x,F) ∈ costs (Y+s • unitBall n) u k) (v : Blade n k) :
    ⟪curvature Y k x v,v⟫ ≤ ⟪F v,v⟫ := by
  obtain ⟨M,hM,hm,hb⟩ := hf
  have h₀ : 0 < coreDist Y x := by rw [coreDist_eq hs.le hx]; exact hs
  exact (Wedge.mono (shape_positive h₀ hd).toLinearMap hM (hm.shape_le hs hx hd) v).trans (hb v)

end Dar.Boundary
