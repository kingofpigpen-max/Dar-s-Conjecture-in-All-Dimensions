module

public import Dar.FormFiniteCharts

@[expose] public section

/-!
# Reflected components in the graph

Take any square-integrable scalar coefficient, mollify it on the
double, and project to the chosen parity. The cut-off component
defines a smooth global form. Both absolute conditions hold and
the component, or any finite sum of such components, belongs to
the domain of the spherical first-order system.
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Halfspace Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {F B H Z : W → ℝ} {t p : ℝ} {e : Plane n}

namespace LocalChart

variable (L : LocalChart o F B t e) {α : Plane n → Form (Plane n) k}

def insert (hα : ContDiff ℝ ∞ α) : SmoothForm (𝓡 (n+1)) (RadialSphere W) ℝ k :=
  L.A.insert (L.C.smooth.smul hα) L.C.compact.smul_right (L.C.supported α)

theorem pull_insert (hα : ContDiff ℝ ∞ α) {z : Plane n} (hz : z ∈ L.A.D.target) :
    parameterPull L.A.param (L.insert hα).val z = L.C.θ z • α z :=
  L.A.pull_insert (L.C.smooth.smul hα) L.C.compact.smul_right (L.C.supported α) hz

theorem outside_insert (hα : ContDiff ℝ ∞ α) {v : RadialSphere W} (hv : v ∉ L.A.region) :
    (L.insert hα).val v = 0 :=
  L.A.outside_insert (L.C.smooth.smul hα) L.C.compact.smul_right (L.C.supported α) hv

theorem absolute_insert (L : LocalChart o (Z-H) (H + p • (Z-H)) t e)
    (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1) (ht : 0 < t)
    {α : Plane n → Form (Plane n) (k+1)} (hα : ContDiff ℝ ∞ α)
    (hi : pull (reflectionMap e) α = α) :
    let β := L.insert hα
    Absolute o H Z p t β.val ∧ Absolute o H Z p t (mextDerivₗ (𝓡 (n+1)) (k+1) β).val :=
  L.A.absolute hH hZ hp ht (L.C.smooth.smul hα) L.C.compact.smul_right
    (L.C.supported α) (L.C.invariant α hi)

end LocalChart

structure Reflected (o : Orientation ℝ W (Fin (n+1+1))) (F B : W → ℝ)
    (t : ℝ) (e : Plane n) (k : ℕ) where
  chart : LocalChart o F B t e
  sign : ℝ
  square : sign * sign = 1
  a : Form (Plane n) k
  g : Plane n → ℝ
  mem : MemLp g 2 volume

namespace Reflected

variable (R : Reflected o F B t e k) (φ : ContDiffBump (0 : Plane n)) {r : ℝ} (hr : 0 < r)

def localForm (x : Plane n) : Form (Plane n) k :=
  smooth e R.sign φ hr R.g x • part e R.sign R.a

theorem regular : ContDiff ℝ ∞ (R.localForm φ hr) :=
  (smooth_contDiff e φ hr R.mem).smul contDiff_const

theorem invariant : pull (reflectionMap e) (R.localForm φ hr) = R.localForm φ hr :=
  invariant_component R.square R.a (fun _ =>
    Kernel.project_parity (mirror e).toContinuousLinearEquiv R.sign
      (fun _ => Submodule.reflection_reflection _ _) R.square _ _)

def form : SmoothForm (𝓡 (n+1)) (RadialSphere W) ℝ k := R.chart.insert (R.regular φ hr)

theorem pull_form {z : Plane n} (hz : z ∈ R.chart.A.D.target) :
    parameterPull R.chart.A.param (R.form φ hr).val z = R.chart.C.θ z • R.localForm φ hr z :=
  R.chart.pull_insert (R.regular φ hr) hz

end Reflected

variable {A : Opens (RadialSphere W)}
  (hH : Support H) (hZ : Support Z) (hs : SmoothAway H) (hz : SmoothAway Z)
  (ht : 0 < t) (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A)
  (hp : p ∈ Icc (0 : ℝ) 1)
  (φ : ContDiffBump (0 : Plane n)) {r : ℝ} (hr : 0 < r)

set_option maxHeartbeats 800000 in
include hs hz hp in
theorem reflected_domain (R : Reflected o (Z-H) (H + p • (Z-H)) t e (k+1)) :
    let S := exactCutoffs (n := n) k hH hZ ht hA
    ∃ z : tests o H Z p t S, (asField (R.form φ hr),z) ∈ domain o S H Z p t := by
  have h := R.chart.absolute_insert hH hZ hp ht (R.regular φ hr) (R.invariant φ hr)
  exact smooth_domain o hH hZ hs hz ht hA hp (R.form φ hr) h.1 h.2

set_option maxHeartbeats 800000 in
include hs hz hp in
theorem reflected_sum_domain {ι : Type*} [Fintype ι]
    (R : ι → Reflected o (Z-H) (H + p • (Z-H)) t e (k+1)) :
    let S := exactCutoffs (n := n) k hH hZ ht hA
    ∃ z : tests o H Z p t S, (∑ i, asField ((R i).form φ hr),z) ∈ domain o S H Z p t := by
  intro S
  choose z hz' using fun i => reflected_domain hH hZ hs hz ht hA hp φ hr (R i)
  refine ⟨∑ i, z i,?_⟩
  rw [prod_mk_sum]
  exact Submodule.sum_mem _ (fun i _ => hz' i)

end

end Dar.Forms.Projective.Pole
