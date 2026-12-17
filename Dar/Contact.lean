module

public import Dar.Bodies
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section

/-!
# Splitting the measure on common normals

Let μ be the part of the surface area measure on which the two support
functions agree. A candidate first moment v can be assigned to one part
of μ precisely when it satisfies the directional lower bounds of
Proposition 1.8. The sufficiency proof uses Hahn–Banach on the graph of
the coordinate map and represents two positive functionals by measures.

The space of normals may be the entire unit sphere. Only μ needs to be
concentrated on the common normals.
-/

open MeasureTheory Set
open scoped CompactlySupported

namespace Dar
namespace Contact

/-! ## Extension on the graph

The linear map A sends a direction z to the function x ↦ z ⋅ u(x).
Working on its graph allows A to have a nontrivial kernel.
-/

private theorem extend_on_graph {E Z : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup Z] [Module ℝ Z] (A : Z →ₗ[ℝ] E) (b : Z →ₗ[ℝ] ℝ)
    (N : E → ℝ) (hzero : N 0 = 0)
    (hhom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x)
    (hadd : ∀ x y, N (x + y) ≤ N x + N y) (h : ∀ z, b z ≤ N (A z)) :
    ∃ F : E →ₗ[ℝ] ℝ, (∀ z, F (A z) = b z) ∧ ∀ x, F x ≤ N x := by
  let T : Z →ₗ[ℝ] E × Z := A.prod LinearMap.id
  let f : E × Z →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range T, (b.comp (LinearMap.snd ℝ E Z)).domRestrict (LinearMap.range T)⟩
  have hf : ∀ x : f.domain, f x ≤ N x.val.1 := by
    rintro ⟨_, z, rfl⟩
    exact h z
  obtain ⟨g, hg, hbound⟩ := exists_extension_of_le_sublinear f (fun x => N x.1)
    (fun c hc x => hhom c hc x.1) (fun x y => hadd x.1 y.1) hf
  refine ⟨g.comp (LinearMap.inl ℝ E Z), ?_, fun x => hbound (x, 0)⟩
  intro z
  have hz : g (0, z) = 0 := by
    refine le_antisymm ((hbound (0, z)).trans_eq hzero) ?_
    have hneg : g (-(0, z)) ≤ 0 := (hbound (-(0, z))).trans_eq (by simp [hzero])
    rwa [map_neg, neg_nonpos] at hneg
  have he : g (A z, z) = b z := hg ⟨T z, z, rfl⟩
  change g (A z, 0) = b z
  rw [← he, show (A z, z) = (A z, 0) + ((0, z) : E × Z) by simp, map_add, hz, add_zero]

/-! ## Positive functionals and dominated measures -/

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private def test (f : X → ℝ) (hf : Continuous f) : C_c(X, ℝ) :=
  ⟨⟨f, hf⟩, (isClosed_tsupport f).isCompact⟩

private theorem integrable_cont {E : Type*} [NormedAddCommGroup E]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact

variable (μ : Measure X) [IsFiniteMeasure μ]

private noncomputable def integralMap : C_c(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := integral_add (integrable_cont f.continuous) (integrable_cont g.continuous)
  map_smul' c f := integral_const_mul c f

private noncomputable def upper (f : C_c(X, ℝ)) : ℝ := ∫ x, max 0 (f x) ∂μ

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
private theorem upper_zero : upper μ 0 = 0 := by simp [upper]

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
private theorem upper_smul (c : ℝ) (hc : 0 < c) (f : C_c(X, ℝ)) :
    upper μ (c • f) = c * upper μ f := by
  unfold upper
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    change max 0 (c * f x) = c * max 0 (f x)
    rw [mul_max_of_nonneg _ _ hc.le, mul_zero])

private theorem upper_add (f g : C_c(X, ℝ)) :
    upper μ (f + g) ≤ upper μ f + upper μ g := by
  have hf : Integrable (fun x => max 0 (f x)) μ :=
    integrable_cont (continuous_const.max f.continuous)
  have hg : Integrable (fun x => max 0 (g x)) μ :=
    integrable_cont (continuous_const.max g.continuous)
  unfold upper
  rw [← integral_add hf hg]
  apply integral_mono (integrable_cont (continuous_const.max (f + g).continuous)) (hf.add hg)
  intro x
  exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

-- The complementary functional is positive too. Its representing
-- measure supplies the part of μ left after the selection.
private theorem represent (F : C_c(X, ℝ) →ₗ[ℝ] ℝ) (h : ∀ f, F f ≤ upper μ f) :
    ∃ ν ρ : Measure X, ν + ρ = μ ∧ ∀ f : C_c(X, ℝ), (∫ x, f x ∂ν) = F f := by
  have hF : ∀ f, 0 ≤ f → 0 ≤ F f := by
    intro f hf
    have hz : upper μ (-f) = 0 := by
      have he : ∀ x, max 0 (-f x) = 0 :=
        fun x => max_eq_left (neg_nonpos.mpr (hf x))
      simp [upper, he]
    have hh := (h (-f)).trans_eq hz
    rwa [map_neg, neg_nonpos] at hh
  have hG : ∀ f, 0 ≤ f → 0 ≤ (integralMap μ - F) f := by
    intro f hf
    apply sub_nonneg.mpr
    have he : ∀ x, max 0 (f x) = f x := fun x => max_eq_right (hf x)
    exact (h f).trans_eq (by simp [upper, he, integralMap])
  let F' := PositiveLinearMap.mk₀ F hF
  let G' := PositiveLinearMap.mk₀ (integralMap μ - F) hG
  let ν := RealRMK.rieszMeasure F'
  let ρ := RealRMK.rieszMeasure G'
  have hsum : ν + ρ = μ := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro g
    have hν : (∫ x, g x ∂ν) = F g := RealRMK.integral_rieszMeasure F' g
    have hρ : (∫ x, g x ∂ρ) = integralMap μ g - F g :=
      RealRMK.integral_rieszMeasure G' g
    change (∫ x, g x ∂(ν + ρ)) = integralMap μ g
    rw [integral_add_measure (f := fun x => g x)
      (integrable_cont g.continuous) (integrable_cont g.continuous),
      hν, hρ, add_sub_cancel]
  exact ⟨ν, ρ, hsum, RealRMK.integral_rieszMeasure F'⟩

private theorem select_linear {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (A : Z →ₗ[ℝ] C_c(X, ℝ)) (b : Z →ₗ[ℝ] ℝ)
    (h : ∀ z, (∫ x, min 0 (A z x) ∂μ) ≤ b z) :
    ∃ ν ρ : Measure X, ν + ρ = μ ∧ ∀ z, (∫ x, A z x ∂ν) = b z := by
  have hup (z : Z) : b z ≤ upper μ (A z) := by
    have he (x : X) : min 0 (A (-z) x) = -max 0 (A z x) := by
      rw [map_neg]
      simpa using min_neg_neg (0 : ℝ) (A z x)
    have hz := h (-z)
    simp_rw [he] at hz
    rw [integral_neg, map_neg, neg_le_neg_iff] at hz
    exact hz
  obtain ⟨F, hF, hdom⟩ := extend_on_graph A b (upper μ) (upper_zero μ)
    (upper_smul μ) (upper_add μ) hup
  obtain ⟨ν, ρ, hν, hrepr⟩ := represent μ F hdom
  exact ⟨ν, ρ, hν, fun z => (hrepr _).trans (hF z)⟩

/-! ## First moments -/

variable {n : ℕ}

private def directionMap (u : X → Space n) (hu : Continuous u) :
    Space n →ₗ[ℝ] C_c(X, ℝ) where
  toFun z := test (fun x => ∑ i, z i * u x i)
    (continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp hu))
  map_add' z w := by
    ext x
    change (∑ i, (z i + w i) * u x i) = (∑ i, z i * u x i) + ∑ i, w i * u x i
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' c z := by
    ext x
    change (∑ i, c * z i * u x i) = c * ∑ i, z i * u x i
    simp only [mul_assoc, Finset.mul_sum]

private def momentMap (v : Space n) : Space n →ₗ[ℝ] ℝ where
  toFun z := ∑ i, z i * v i
  map_add' z w := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

end Contact

open Contact

/-- Split the common part into two positive measures, prescribing the
first moment of the first part. -/
theorem contact_split {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {n : ℕ}
    (u : X → Space n) (hu : Continuous u) (v : Space n)
    (h : ∀ z : Space n, (∫ x, min 0 (∑ i, z i * u x i) ∂μ) ≤ ∑ i, z i * v i) :
    ∃ ν ρ : Measure X, ν + ρ = μ ∧ (∫ x, u x ∂ν) = v := by
  obtain ⟨ν, ρ, hν, hm⟩ := select_linear μ (directionMap u hu) (momentMap v) h
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ ((Measure.le_add_right le_rfl).trans_eq hν)
  have hi : Integrable u ν := integrable_cont hu
  refine ⟨ν, ρ, hν, ?_⟩
  funext i
  let p : Space n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he : (∫ x, ∑ j, (Pi.single i 1 : Space n) j * u x j ∂ν) =
      ∑ j, (Pi.single i 1 : Space n) j * v j := hm (Pi.single i 1)
  calc
    (∫ x, u x ∂ν) i = ∫ x, u x i ∂ν := (p.integral_comp_comm hi).symm
    _ = v i := by simpa [Pi.single_apply] using he

/-- The selection step in Proposition 1.8. A finite measure on a compact
normal space admits a submeasure of prescribed first moment whenever
the directional inequalities hold. The moment map u may be the inclusion
of the unit sphere into the ambient coordinate space. -/
theorem contact_selection {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {n : ℕ}
    (u : X → Space n) (hu : Continuous u) (v : Space n)
    (h : ∀ z : Space n, (∫ x, min 0 (∑ i, z i * u x i) ∂μ) ≤ ∑ i, z i * v i) :
    ∃ ν : Measure X, ν ≤ μ ∧ (∫ x, u x ∂ν) = v := by
  obtain ⟨ν, ρ, hs, hm⟩ := contact_split μ u hu v h
  exact ⟨ν, (Measure.le_add_right le_rfl).trans_eq hs, hm⟩

end Dar
