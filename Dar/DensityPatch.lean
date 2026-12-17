module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal

namespace Dar.Boundary.Chart

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {η : Measure X} [IsFiniteMeasure η] {ν : Y → Measure X}
  {Γ : X → Set Y} {A : ℕ → Set X} {O : ℕ → Set Y}

/-!
# Smooth densities for sections in a parameter box

The coefficient functions are strictly positive in the box. Consequently
the density at a fixed normal is either everywhere positive or identically
zero there. The exceptional null set need never depend on a parameter.
-/

structure DensityPatch (η : Measure X) (ν : Y → Measure X) (a : Set X) (o : Set Y) where
  g : X × Y → ℝ
  measurable : Measurable g
  nonneg : ∀ x y, y ∈ o → 0 ≤ g (x,y)
  smooth : ∀ x, ContDiffOn ℝ 2 (fun y => g (x,y)) o
  sign : ∀ x, (∀ y ∈ o, 0 < g (x,y)) ∨ (∀ y ∈ o, g (x,y) = 0)
  represents : ∀ y ∈ o, (ν y).restrict a = η.withDensity (fun x => ENNReal.ofReal (g (x,y)))

omit [SecondCountableTopology Y] in
theorem density_patch {a : Set X} {o : Set Y} (ho : IsOpen o) {m : ℕ}
    (c : Fin m → Y → ℝ) (μ : Fin m → Measure X)
    (h : ∀ j, IsFiniteMeasure (μ j) ∧ μ j ≪ η ∧ ContDiffOn ℝ 2 (c j) o ∧ ∀ y ∈ o, 0 < c j y)
    (he : ∀ y ∈ o, (ν y).restrict a = ∑ j, ENNReal.ofReal (c j y) • μ j) :
    Nonempty (DensityPatch η ν a o) := by
  classical
  let d (j : Fin m) (x : X) := ((μ j).rnDeriv η x).toReal
  let C (j : Fin m) := o.piecewise (c j) (0 : Y → ℝ)
  have hc (j) : Measurable (C j) := (h j).2.2.1.continuousOn.measurable_piecewise
    continuous_zero.continuousOn ho.measurableSet
  have hr (j) {y} (hy : y ∈ o) : C j y = c j y := piecewise_eq_of_mem _ _ _ hy
  have hp (j) {y} (hy : y ∈ o) : 0 < C j y := by rw [hr j hy]; exact (h j).2.2.2 y hy
  have hd (j) : Measurable (d j) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hn (j x) : 0 ≤ d j x := ENNReal.toReal_nonneg
  refine ⟨⟨fun z => ∑ j, C j z.2 * d j z.1,?_,?_,?_,?_,?_⟩⟩
  · exact Finset.measurable_fun_sum _ fun j _ => ((hc j).comp measurable_snd).mul
      ((hd j).comp measurable_fst)
  · intro x y hy
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j hy).le (hn j x)
  · intro x
    change ContDiffOn ℝ 2 (fun y => ∑ j, C j y * d j x) o
    exact ContDiffOn.sum fun j _ => ((h j).2.2.1.congr fun _ hy => hr j hy).mul contDiffOn_const
  · intro x
    by_cases hx : ∃ j, 0 < d j x
    · obtain ⟨j,hj⟩ := hx
      exact Or.inl fun y hy => Finset.sum_pos' (fun i _ => mul_nonneg (hp i hy).le (hn i x))
        ⟨j,Finset.mem_univ _,mul_pos (hp j hy) hj⟩
    · push Not at hx
      right
      intro y _
      exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (le_antisymm (hx j) (hn j x))
  · intro y hy
    ext s hs
    rw [he y hy,sum_apply,withDensity_apply _ hs]
    have eq (x : X) : ENNReal.ofReal (∑ j, C j y * d j x) =
        ∑ j, ENNReal.ofReal (c j y) * ENNReal.ofReal (d j x) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hp j hy).le (hn j x)]
      exact Finset.sum_congr rfl fun j _ => by rw [ENNReal.ofReal_mul (hp j hy).le,hr j hy]
    simp only [eq]
    rw [lintegral_finsetSum (f := fun j x => ENNReal.ofReal (c j y) * ENNReal.ofReal (d j x)) _ fun j _ => measurable_const.mul (hd j).ennreal_ofReal]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (h j).1
    rw [smul_apply,smul_eq_mul,lintegral_const_mul _ (hd j).ennreal_ofReal]
    congr 1
    have hd' : (fun x => ENNReal.ofReal (d j x)) =ᵐ[η] (μ j).rnDeriv η := by
      filter_upwards [Measure.rnDeriv_lt_top (μ j) η] with x hx
      exact ENNReal.ofReal_toReal hx.ne
    rw [← withDensity_apply _ hs,withDensity_congr_ae hd',Measure.withDensity_rnDeriv_eq _ _ (h j).2.1]

end Dar.Boundary.Chart
