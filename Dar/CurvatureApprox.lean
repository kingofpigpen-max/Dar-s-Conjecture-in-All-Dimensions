module

public import Dar.ShapeContinuity
public import Dar.EllipsoidSpan
public import Dar.CurvatureShift

@[expose] public section

/-!
# Approximation by ellipsoid tests

At one normal direction the quadratic form on any exterior vector
can be evaluated by a finite collection of ellipsoid tests. Localizing
on the normal sphere gives continuity of its integrated value, with
a fixed positive parallel radius throughout the approximation.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor Ellipsoid ShapeTests

variable {n k : ℕ} [NeZero n] {K Y B : ConvexBody (E n)} {s : ℝ}

private noncomputable def ellipsoidFunction (T : E n →L[ℝ] E n) (k : ℕ) (p : Data n) : ℝ :=
  pair (test T k p.1) (exteriorPower.map k p.2.toLinearMap).toContinuousLinearMap

private theorem ellipsoid_stable (hn : 2 ≤ n) (hs : 0 < s) (hk : k ≤ n)
    {T : E n →L[ℝ] E n} (h : Function.Injective T) :
    Stable s (ellipsoidFunction T k) := by
  refine ⟨(pair_continuous n k).comp (((continuous_test h k).comp continuous_fst).prodMk
    ((continuous_exteriorPower k).comp continuous_snd)),?_⟩
  intro Y hi f hf
  exact tendsto_coefficient hn hi hs rfl h hf k hk (M := id) tendsto_id

theorem continuousAt_curvatureValue
    (hn : 2 ≤ n) (hk : k ≤ n) (hs : 0 < s)
    (hi : (0 : E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n)))
    {f : U n → ℝ} (hf : Continuous f) (v : Blade n k) :
    ContinuousAt (fun X => curvatureValue (X+s • unitBall n) X f v) Y := by
  let G := fun p : Data n => ⟪exteriorPower.map k p.2.toLinearMap v,v⟫ * f p.1
  have h₀ : Continuous (fun A : CurvatureOp n k => ⟪A v,v⟫) := by fun_prop
  have hc : Continuous G :=
    (h₀.comp ((continuous_exteriorPower k).comp continuous_snd)).mul (hf.comp continuous_fst)
  apply continuousAt_sample hn hi hs hc
  intro u
  obtain ⟨m,T,a,ht,ha⟩ := exists_decomposition u v
  refine ⟨_,Stable.sum hn hs (fun i => ellipsoidFunction (T i) k)
    (fun i _ => a i * f u) (fun i => ellipsoid_stable hn hs hk (ht i))
    (fun _ => continuous_const),?_⟩
  intro A hp
  unfold G ellipsoidFunction
  rw [ha _ hp.2.1 hp.2.2,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

end Dar.Boundary
