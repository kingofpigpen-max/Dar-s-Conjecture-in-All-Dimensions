module

public import Dar.TestApprox
public import Dar.ShellPatch
public import Dar.GibbsUniform
public import Dar.GibbsIdentity

@[expose] public section

/-!
# Compactly supported tests on varying annuli
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped ContDiff RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

noncomputable section

variable {n k : ℕ} [NeZero n]
    {K Y : ConvexBody (E n)} {r R a b h s : ℝ}
    {A : Opens (U n)} {J B D : Set (U n)}

def shellField (K : ConvexBody (E n)) (ξ : U n → Blade n k) :=
  (annulus K 1 2).indicator (shellTest K ξ)

theorem shellField_measurable (hi : (0:E n) ∈ interior (K : Set (E n)))
    (hs : 0<s) (he : K=Y+s • unitBall n) {ξ : U n → Blade n k} (hξ : Continuous ξ) :
    Measurable (shellField K ξ) :=
  (Over.indicator_measurable (compact_annulus hi hs he).measurableSet
    (continuousOn_iff_continuous_domRestrict.mp
      (shellTest_continuous hi hs he hξ)).stronglyMeasurable).measurable

theorem shellTest_vanish {ξ : U n → Blade n k} {y : E n}
    (h0 : ξ (normal K (Boundary.radial K y)) = 0) : shellTest K ξ y = 0 := by
  simp [shellTest,h0]

namespace Family
variable {I : Type} [MetricSpace I] [CompactSpace I] {Z : I → ConvexBody (E n)}
    (P : Family Z r R)

include P in
theorem test (hn : 2 ≤ n) {ξ : U n → Blade n k} (hξ : Continuous ξ)
    (hz : EqOn ξ 0 Jᶜ) (hJB : J ⊆ interior B) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, ∃ f : powersetCard (Fin n) (k+1) → E n → ℝ,
      (∀ l, ContDiff ℝ ∞ (f l) ∧ tsupport (f l) ⊆ patch (Z i) B ∧
        ∀ y ∈ patch (Z i) B, ‖fderiv ℝ (f l) y‖ ≤ M) ∧
      IntegrableOn (fun y => ‖shellField (Z i) ξ y -
        ∑ l, f l y • ιMulti_family ℝ (k+1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis l‖^2)
          (patch (Z i) B) ∧
      (∫ y in patch (Z i) B, ‖shellField (Z i) ξ y -
        ∑ l, f l y • ιMulti_family ℝ (k+1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis l‖^2)
          ≤ ε := by
  let ρ := fun i y => ‖gradient (Boundary.potential (Z i)) y‖
  let W := {p : I × E n | ρ p.1 p.2 ∈ Ioo (1/2:ℝ) 3 ∧
    normal (Z p.1) (Boundary.radial (Z p.1) p.2) ∈ interior B}
  have ho : IsOpen W := P.patch_open isOpen_interior
  have hn' (i : I) : ∀ᵐ y ∂volume, ρ i y ≠ 1 ∧ ρ i y ≠ 2 :=
    (P.annulus_null hn i zero_lt_one).and (P.annulus_null hn i (by norm_num : (0:ℝ)<2))
  have hw (i : I) (y : E n) (hy : ρ i y ∈ Icc (1:ℝ) 2)
      (hne : shellTest (Z i) ξ y ≠ 0) : (i,y) ∈ W := by
    refine ⟨⟨lt_of_lt_of_le (by norm_num) hy.1, lt_of_le_of_lt hy.2 (by norm_num)⟩,hJB ?_⟩
    by_contra h
    exact hne (shellTest_vanish (hz h))
  obtain ⟨M,hM,hm⟩ := test_approx W ho ρ P.gradient_continuous.norm hn'
    (fun i => shellTest (Z i) ξ) (P.shell_continuous hξ) hw (2/(R⁻¹^2/2))
      (fun i y hy => P.norm_bound i y hy.2) hε
  refine ⟨M,hM,fun i => ?_⟩
  obtain ⟨f,hf,ht,hp⟩ := hm i
  refine ⟨f,?_,ht.integrableOn,?_⟩
  · intro l
    refine ⟨(hf l).1,fun y hy => ?_,fun y _ => (hf l).2.2 y⟩
    obtain ⟨hy',hu⟩ := (hf l).2.1 hy
    exact ⟨⟨hy'.1.le,hy'.2.le⟩,interior_subset hu⟩
  · exact (setIntegral_le_integral ht (Eventually.of_forall fun _ => sq_nonneg _)).trans hp


omit [CompactSpace I] in
include P in
theorem charge (hB : IsCompact B) :
    ∃ C : ℝ, 0<C ∧ ∀ i, ∀ h ∈ Ioc (0:ℝ) 1,
      (∫ y in patch (Z i) B, Gibbs.charge (Boundary.potential (Z i)) h y) ≤ C := by
  obtain ⟨L,hL⟩ := P.lipschitz
  let T := 3/(R⁻¹^2/2)
  obtain ⟨C,hC,h⟩ := uniform_charge n P.parameter.positive T (L*T)
  refine ⟨C,hC,fun i h' hh => (h (P.potential i) (P.parameter.lower i)
    (potential_zero _) ?_ (patch (Z i) B) (P.patch_compact i hB).measurableSet ?_ h' hh).2⟩
  · intro y hy
    have hy' := (hL i).dist_le_mul y 0
    rw [gradient_zero,dist_zero_right,dist_zero_right] at hy'
    exact hy'.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) L.coe_nonneg)
  · exact fun y hy => mem_closedBall_zero_iff.mpr (P.norm_bound i y hy.1.2)

end Family

end
end Dar.Boundary.Smoothing
