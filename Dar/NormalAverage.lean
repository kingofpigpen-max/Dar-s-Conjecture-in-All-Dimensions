module

public import Dar.NormalRay
public import Mathlib.Analysis.Convex.Integral

@[expose] public section

/-!
# Averaging representatives of a fixed period class

The restrictions of the smooth representatives form a convex set of
continuous fields on the compact patch. Its closure contains the
integral of any continuous family of these fields. This argument does
not require regularity of the representatives outside the patch to be
uniform in the parameter.
-/

open TauCeti Module Set Metric Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology

namespace Dar.Vanishing

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m k : ℕ} [Fact (finrank ℝ V = m+1)] {A : Opens (RadialSphere V)}
  {J : Set (RadialSphere V)}
  {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {S : Set X} {μ : Measure X} [IsProbabilityMeasure μ]

theorem normalVector_linear (η ξ : closedForms (𝓡 m) A k) (b c : ℝ) (u : RadialSphere V) :
    normalVector (b • η + c • ξ) u = b • normalVector η u + c • normalVector ξ u := by
  by_cases h : Nonempty A
  · simp only [normalVector,dite_eq_left h,pull,Submodule.coe_add,
      Submodule.coe_smul_of_tower,mpullback_add,mpullback_smul,Pi.add_apply,Pi.smul_apply]
    exact (map_add (alternatingFormEquiv V k).symm _ _).trans (congrArg₂ (· + ·)
      (map_smul (alternatingFormEquiv V k).symm b _)
      (map_smul (alternatingFormEquiv V k).symm c _))
  · simp [normalVector,h]

theorem normal_average (η : closedForms (𝓡 m) A k) (hk : 1 ≤ k)
    (hj : IsCompact J) (hs : IsCompact S) (hμ : ∀ᵐ x ∂μ, x ∈ S)
    {f : X → RadialSphere V → ⋀[ℝ]^k V}
    (hc : Continuous (fun p : S × J => f p.1.val p.2.val))
    (hf : ∀ x ∈ S, ∃ φ : closedForms (𝓡 m) A k,
      periods (𝓡 m) A hk φ = periods (𝓡 m) A hk η ∧ EqOn (normalVector φ) (f x) J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : closedForms (𝓡 m) A k, periods (𝓡 m) A hk φ = periods (𝓡 m) A hk η ∧
      ∀ u ∈ J, ‖normalVector φ u - ∫ x, f x u ∂μ‖ ≤ ε := by
  classical
  let : CompactSpace J := isCompact_iff_compactSpace.mp hj
  let R : Set C(J,↥(⋀[ℝ]^k V)) := {g | ∃ φ : closedForms (𝓡 m) A k,
    periods (𝓡 m) A hk φ = periods (𝓡 m) A hk η ∧ ∀ u : J, g u = normalVector φ u.val}
  have hR : Convex ℝ R := by
    rintro g ⟨φ,hφ,hg⟩ g' ⟨ξ,hξ,hg'⟩ b c _ _ hbc
    refine ⟨b • φ + c • ξ,?_,?_⟩
    · rw [map_add,map_smul,map_smul,hφ,hξ,←add_smul,hbc,one_smul]
    · intro u
      rw [normalVector_linear,← hg u,← hg' u]
      rfl
  let g₀ : C(↥S,C(↥J,↥(⋀[ℝ]^k V))) :=
    ContinuousMap.curry ⟨fun p : S × J => f p.1.val p.2.val,hc⟩
  let g : X → C(↥J,↥(⋀[ℝ]^k V)) := fun x => if hx : x ∈ S then g₀ ⟨x,hx⟩ else 0
  have he (x : X) (hx : x ∈ S) : g x = g₀ ⟨x,hx⟩ := dite_eq_left hx
  have hg : ContinuousOn g S := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h : S.domRestrict g = g₀ := funext fun x => he x.val x.property
    rw [h]
    exact g₀.continuous
  have hi : Integrable g μ := by
    have h := hg.integrableOn_compact (μ:=μ) hs
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hμ] at h
  have hmem : (∫ x, g x ∂μ) ∈ closure R := by
    apply hR.closure.integral_mem isClosed_closure _ hi
    filter_upwards [hμ] with x hx
    obtain ⟨φ,hφ,hφ'⟩ := hf x hx
    rw [he _ hx]
    exact subset_closure ⟨φ,hφ,fun u => (hφ' u.property).symm⟩
  obtain ⟨G,⟨φ,hφ,hG⟩,hε'⟩ := Metric.mem_closure_iff.mp hmem ε hε
  rw [dist_comm,dist_eq_norm] at hε'
  refine ⟨φ,hφ,fun u hu => ?_⟩
  let u' : J := ⟨u,hu⟩
  have he' : (∫ x, g x ∂μ) u' = ∫ x, f x u ∂μ := by
    rw [ContinuousMap.integral_apply hi]
    apply integral_congr_ae
    filter_upwards [hμ] with x hx
    rw [he _ hx]
    rfl
  have h : G u' = normalVector φ u := hG u'
  rw [← he',← h]
  exact ((G - ∫ x, g x ∂μ).norm_coe_le_norm u').trans hε'.le

variable {ψ : X → V → V}

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem rayVector_continuous (a : A) (η : closedForms (𝓡 m) A k)
    (hc : ∀ x ∈ S, ∀ u ∈ J, ψ x u.val ∈ radialCone A)
    (hv : Continuous (fun p : S × J => ψ p.1.val p.2.val.val))
    (hd : Continuous (fun p : S × J =>
      fderiv ℝ (ψ p.1.val ∘ NormedSpace.normalize) p.2.val.val)) :
    Continuous (fun p : S × J => rayVector a η (ψ p.1.val) p.2.val) := by
  have hb : Continuous (fun p : S × J => pull a η (ψ p.1.val p.2.val.val)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (pull_smooth_cone a η (hc _ p.1.property _ p.2.property)).continuousAt.comp
        (f := fun p : S × J => ψ p.1.val p.2.val.val) hv.continuousAt
  apply (alternatingFormEquiv V k).symm.toLinearMap.continuous_of_finiteDimensional.comp
  exact continuous_iff_continuousAt.mpr fun p =>
    (ContinuousAlternatingMap.hasStrictFDerivAt_compContinuousLinearMap _).continuousAt.comp
      (hb.prodMk hd).continuousAt

theorem ray_average (a : A) (η : closedForms (𝓡 m) A k) (hk : 1 ≤ k)
    (hj : IsCompact J) (hJ : J ⊆ A) (hs : IsCompact S) (hμ : ∀ᵐ x ∂μ, x ∈ S)
    (hp : ∀ x ∈ S, ∀ u : RadialSphere V, ContDiffAt ℝ ∞ (ψ x) u.val)
    (hc : ∀ x ∈ S, ∀ u ∈ J, ∀ t ∈ Icc (0:ℝ) 1,
      (1-t) • u.val+t • ψ x u.val ∈ radialCone A)
    (hv : Continuous (fun p : S × J => ψ p.1.val p.2.val.val))
    (hd : Continuous (fun p : S × J =>
      fderiv ℝ (ψ p.1.val ∘ NormedSpace.normalize) p.2.val.val))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : closedForms (𝓡 m) A k, periods (𝓡 m) A hk φ = periods (𝓡 m) A hk η ∧
      ∀ u ∈ J, ‖normalVector φ u - ∫ x, rayVector a η (ψ x) u ∂μ‖ ≤ ε := by
  have hc' (x) (hx : x ∈ S) (u) (hu : u ∈ J) : ψ x u.val ∈ radialCone A := by
    simpa using hc x hx u hu 1 ⟨zero_le_one,le_rfl⟩
  exact normal_average η hk hj hs hμ (f:=fun x => rayVector a η (ψ x))
    (rayVector_continuous a η hc' hv hd)
    (fun x hx => ray_representative a η hk hj hJ (hp x hx) (hc x hx)) hε

end
end Dar.Vanishing
