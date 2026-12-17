module

public import Dar.FormGraph
public import Dar.FormLocal

@[expose] public section

/-!
# Assembly of a finite family of boundary charts

The localized smoothings are returned to the reference space by
bounded linear maps. The partition identity concerns the original
components, before smoothing. The differential and its adjoint are
specified by a finite list of first- and zeroth-order coordinate
expressions.
-/

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Dar.Forms.FirstOrder

open Halfspace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {e : E} {φ : ContDiffBump (0 : E)}

/-- A finite resolution of the identity by localized components. -/
structure Resolution (e : E) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  size : ℕ
  localize : Fin size → Component e H
  assemble : Fin size → Lp ℝ 2 (localMeasure e) →L[ℝ] H
  partition : ∀ a, ∑ i, assemble i ((localize i).base a) = a

namespace Resolution

variable (P : Resolution e H) (φ : ContDiffBump (0 : E))

def average {r : ℝ} (hr : 0 < r) (a : H) : H :=
  ∑ i, P.assemble i ((P.localize i).smoothed φ hr a)

theorem average_limit {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (ht : Tendsto r atTop atTop) (a : H) :
    Tendsto (fun i => P.average φ (hr i) a) atTop (𝓝 a) := by
  have h (j : Fin P.size) :
      Tendsto (fun i => P.assemble j ((P.localize j).smoothed φ (hr i) a))
        atTop (𝓝 (P.assemble j ((P.localize j).base a))) :=
    ((P.assemble j).continuous.tendsto _).comp ((P.localize j).smoothed_limit φ hr ht a)
  simpa only [P.partition] using! tendsto_finsetSum Finset.univ (fun j _ => h j)

end Resolution

variable (D : FirstOrder H G)

/-- The coordinate identities needed in the smoothing argument.
The field `transform` gives the smoothed test in the adjoint system.
The field `residual` is the value of the differential on the assembled
smooth representative. No norm estimate on this field is assumed. -/
structure Charts (e : E) (φ : ContDiffBump (0 : E)) where
  normal : e ≠ 0
  resolution : Resolution e H
  size : ℕ
  term : Fin size → Term e H G
  scale : ℕ → ℝ
  positive : ∀ i, 0 < scale i
  large : Tendsto scale atTop atTop
  residual : ℕ → H → G
  transform : ℕ → G → G
  smooth : ∀ i a, (resolution.average φ (positive i) a,residual i a) ∈ D.graph
  tests : ∀ i, ∀ y ∈ D.test, transform i y ∈ D.test
  expansion : ∀ i, ∀ y ∈ D.test, ∀ a,
    ⟪residual i a,y⟫ - ⟪a,D.adj (transform i y)⟫ =
      ∑ j, (term j).value φ (positive i) a y

namespace Charts

variable (P : D.Charts e φ)

def smoothing : D.Smoothing where
  J i a := (P.resolution.average φ (P.positive i) a,P.residual i a)
  values := P.smooth
  approximation := P.resolution.average_limit φ P.positive P.large
  C := ∑ j, (P.term j).constant φ
  commutator := by
    intro i y hy
    refine ⟨P.transform i y,P.tests i y hy,fun a => ?_⟩
    dsimp only
    rw [P.expansion i y hy a,Finset.sum_mul,Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      fun j _ => (P.term j).estimate φ P.normal (P.positive i) a y)

variable [CompleteSpace H] [CompleteSpace G]

include P in
theorem approximation {a : H} (ha : ∀ y ∈ D.test, ⟪a,D.adj y⟫ = 0) :
    ∃ p : ℕ → H × G, (∀ i, p i ∈ D.graph) ∧
      Tendsto (fun i => (p i).1) atTop (𝓝 a) ∧
      Tendsto (fun i => (p i).2) atTop (𝓝 0) :=
  D.approximation (P.smoothing D) ha

end Charts

end

end Dar.Forms.FirstOrder
