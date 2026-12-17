module

public import Dar.AlexanderZero
public import PaperLib.AlgebraicTopology.Duality.ReducedAlexander

@[expose] public section

/-!
# One-point compactification in a prescribed sphere

We choose the pole in the complement and pull back through a single
chart. The complement in the compactification is then the inverse
image of the original complement, including the pole.
-/

open CategoryTheory Limits TauCeti AlgebraicGeometry AlgebraicTopology Set Topology Metric Module

namespace Dar.Vanishing

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {X : Type} [TopologicalSpace X]

theorem sphere_chart (z : sphere (0 : E) 1) :
    ∃ d : ℕ, finrank ℝ E = d + 1 ∧
      ∃ e : SphereComp (EuclideanSpace ℝ (Fin d)) ≃ₜ sphere (0 : E) 1,
        e (sphereInfty _) = z := by
  have hpos : 0 < finrank ℝ E := by
    apply finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨z.val,fun hz => ?_⟩
    have h : ‖z.val‖ = 1 := by simp
    rw [hz,norm_zero] at h
    exact zero_ne_one h
  let d := finrank ℝ E - 1
  have hd : finrank ℝ E = d + 1 := by unfold d; omega
  let F := EuclideanSpace ℝ (Fin d)
  have hd' : finrank ℝ E = finrank ℝ F + 1 := by simpa [F] using hd
  exact ⟨d,hd,change_pole
    (sphereParametrization (F := F) (sphereCompHomeoTopCatSphere F) hd') (sphereInfty _) z⟩

variable (e : SphereComp F ≃ₜ X) {A B : Set X}

/-- The preimage of A under the chart from F into the compact space X. -/
def chartSet (A : Set X) : Set F := stereoIncl F ⁻¹' (e ⁻¹' A)

theorem chartSet_open (ho : IsOpen A) : IsOpen (chartSet e A) :=
  (ho.preimage e.continuous).preimage (stereoIncl F).hom.continuous

theorem chartSet_mono (i : A ⊆ B) : chartSet e A ⊆ chartSet e B := fun _ hx => i hx

theorem chart_range (hz : e (sphereInfty F) ∉ A) :
    e ⁻¹' A ⊆ range (stereoIncl F) := by
  rw [range_stereoIncl]
  intro x hx h
  obtain rfl : x = sphereInfty F := h
  exact hz hx

theorem chart_complement (hz : e (sphereInfty F) ∉ A) :
    closedCompactify F (chartSet e A)ᶜ = e ⁻¹' Aᶜ := by
  apply compl_injective
  rw [compl_closedCompactify,compl_compl,← preimage_compl,compl_compl]
  exact image_preimage_eq_of_subset (chart_range e hz)

/-- Restriction of the chart to A, provided the pole is omitted. -/
def chartEquiv (hz : e (sphereInfty F) ∉ A) : ↥(chartSet e A) ≃ₜ A :=
  (restrictChart (isOpenEmbedding_stereoIncl F).toIsEmbedding (chart_range e hz)).trans
    (e.subtype fun _ => Iff.rfl)

theorem chartEquiv_apply (hz : e (sphereInfty F) ∉ A) (x : ↥(chartSet e A)) :
    (chartEquiv e hz x).val = e (stereoIncl F x.val) := rfl

/-- An isomorphism from reduced homology in the chart to reduced homology
on the level set, with arbitrary module coefficients. -/
def chartIso {R : Type} [Ring R] (M : ModuleCat.{0} R) (hz : e (sphereInfty F) ∉ A) (k : ℕ) :
    (reducedSingularHomologyFunctor M k).obj (TopCat.of ↥(chartSet e A)) ≅
      (reducedSingularHomologyFunctor M k).obj (TopCat.of ↥A) :=
  (reducedSingularHomologyFunctor M k).mapIso (TopCat.isoOfHomeo (chartEquiv e hz))

theorem chartIso_naturality {R : Type} [Ring R] (M : ModuleCat.{0} R)
    (hz : e (sphereInfty F) ∉ B) (i : A ⊆ B) (k : ℕ) :
    (chartIso e M (fun hx => hz (i hx)) k).hom ≫
        (reducedSingularHomologyFunctor M k).map (TopCat.ofHom (ContinuousMap.inclusion i)) =
      (reducedSingularHomologyFunctor M k).map
          (TopCat.ofHom (ContinuousMap.inclusion (chartSet_mono e i))) ≫
        (chartIso e M hz k).hom := by
  unfold chartIso
  simp only [CategoryTheory.Functor.mapIso_hom,← CategoryTheory.Functor.map_comp]
  rfl

end

end Dar.Vanishing
