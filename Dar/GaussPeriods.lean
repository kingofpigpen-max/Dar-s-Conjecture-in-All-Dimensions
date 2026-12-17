module

public import Dar.DeRham
public import Dar.GaussPullback
public import PaperLib.Geometry.Manifold.DeRham.PoincareDuality
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset

@[expose] public section

/-!
# Compactly supported tests for the pullback to the boundary

The radial Gauss map need only be continuous. We first pull back on
singular cohomology and then take a smooth representative in the radial
coordinates. Its integral against a compactly supported closed form is
independent of this choice.
-/

open TauCeti Manifold.DeRham TopologicalSpace Module Set
open scoped ContDiff Manifold ENNReal

namespace Dar.Vanishing

noncomputable section

section Manifold

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] {k l : ℕ}
  (o : TauCeti.Manifold.Orientation I M (Fin (k+l))) (hk : 1 ≤ k)

/-- Test a cohomology class, given by its periods, against a compactly
supported closed form of complementary degree. -/
def compactPeriods (φ : Module.Dual ℝ (singularGroup k M)) :
    compactlySupportedClosedForms I M l →ₗ[ℝ] ℝ :=
  (poincareDualityEquiv o ((deRhamDual I M hk).symm φ)).comp
    (compactlySupportedDeRhamCohomology.mk I l)

/-- The pairing is the integral of a wedge product for any smooth
representative of the prescribed class. -/
theorem compactPeriods_integral (η : closedForms I M k)
    (ψ : compactlySupportedClosedForms I M l) :
    compactPeriods o hk (periods I M hk η) ψ =
      integralTopForm o (RoughForm.wedge (η.val : RoughForm I M ℝ k) ψ.val.val) := by
  unfold compactPeriods periods
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    poincareDualityEquiv_apply,poincarePairing_mk]

/-- Compactly supported closed tests detect all classes on a possibly
noncompact manifold. -/
theorem compactPeriods_eq_zero_iff (φ : Module.Dual ℝ (singularGroup k M)) :
    compactPeriods o hk φ = 0 ↔ φ = 0 := by
  constructor
  · intro he
    have hz : poincareDualityEquiv o ((deRhamDual I M hk).symm φ) = 0 := by
      ext c
      obtain ⟨ψ,rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I l c
      exact LinearMap.congr_fun he ψ
    rwa [LinearEquiv.map_eq_zero_iff,LinearEquiv.map_eq_zero_iff] at hz
  · rintro rfl
    simp [compactPeriods]

end Manifold

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (finrank ℝ V = m + 1)]
  {k : ℕ} {K : Set V} {N : C(RadialSphere V,RadialSphere V)}
  {A : Opens (RadialSphere V)}

/-- Radial coordinates on the part of the boundary with normal in A. -/
abbrev gaussDomain (N : C(RadialSphere V,RadialSphere V)) (A : Opens (RadialSphere V)) :
    Opens (RadialSphere V) := ⟨N ⁻¹' (A : Set _),A.isOpen.preimage N.continuous⟩

/-- Use the outward orientation on the sphere of radial directions. -/
def radialOrientation (A : Opens (RadialSphere V)) (hkm : k ≤ m) :
    TauCeti.Manifold.Orientation (𝓡 m) A (Fin (k + (m-k))) :=
  (((finBasisOfFinrankEq ℝ V (show finrank ℝ V = m+1 from Fact.out)).orientation.sphereOrientation
    ).restrict A).reindex (finCongr (Nat.add_sub_of_le hkm).symm)

/-- Compact test forms on the inverse image of the normal level. -/
abbrev GaussTests (N : C(RadialSphere V,RadialSphere V)) (A : Opens (RadialSphere V))
    (m k : ℕ) [Fact (finrank ℝ V = m+1)] :=
  ↥(compactlySupportedClosedForms (𝓡 m) (gaussDomain N A) (m-k))

/-- Pairing with the pullback class on the radial inverse image. -/
def gaussPeriods (N : C(RadialSphere V,RadialSphere V)) (A : Opens (RadialSphere V))
    (hk : 1 ≤ k) (hkm : k ≤ m) (φ : Module.Dual ℝ (singularGroup k A)) :
    GaussTests N A m k →ₗ[ℝ] ℝ :=
  compactPeriods (radialOrientation (gaussDomain N A) hkm) hk
    (φ.comp (singularMap k (gaussMap N (A : Set (RadialSphere V)))))

/-- A smooth representative on the radial domain gives the pairing by
ordinary integration. No differentiability of the Gauss map is required. -/
theorem gaussPeriods_integral (hk : 1 ≤ k) (hkm : k ≤ m)
    (φ : Module.Dual ℝ (singularGroup k A)) (η : closedForms (𝓡 m) (gaussDomain N A) k)
    (hη : periods (𝓡 m) (gaussDomain N A) hk η =
      φ.comp (singularMap k (gaussMap N (A : Set (RadialSphere V)))))
    (ψ : GaussTests N A m k) :
    gaussPeriods N A hk hkm φ ψ =
      integralTopForm (radialOrientation (gaussDomain N A) hkm)
        (RoughForm.wedge (η.val : RoughForm (𝓡 m) (gaussDomain N A) ℝ k) ψ.val.val) := by
  rw [gaussPeriods,← hη,compactPeriods_integral]

/-- For a smooth Gauss map the representative can be taken to be the
ordinary pullback of the original closed form. -/
theorem gaussPeriods_mpullback (hk : 1 ≤ k) (hkm : k ≤ m)
    (hN : ContMDiff (𝓡 m) (𝓡 m) ∞
      (show gaussDomain N A → A from gaussMap N (A : Set (RadialSphere V))))
    (η : closedForms (𝓡 m) A k) (ψ : GaussTests N A m k) :
    gaussPeriods N A hk hkm (periods (𝓡 m) A hk η) ψ =
      integralTopForm (radialOrientation (gaussDomain N A) hkm)
        (RoughForm.wedge
          ((closedForms.mpullback _ hN k η).val : RoughForm (𝓡 m) (gaussDomain N A) ℝ k)
          ψ.val.val) :=
  gaussPeriods_integral hk hkm _ _ (periods_naturality _ _ hN hk η) ψ

theorem IsRadialGauss.gaussPeriods_eq_zero_iff (h : IsRadialGauss K N)
    (hc : IsCompact K) (hv : Convex ℝ K) (h0 : (0 : V) ∈ interior K)
    (hk : 1 ≤ k) (hkm : k ≤ m) (φ : Module.Dual ℝ (singularGroup k A)) :
    gaussPeriods N A hk hkm φ = 0 ↔ φ = 0 := by
  rw [gaussPeriods,compactPeriods_eq_zero_iff]
  exact ⟨fun he => h.injective hc hv h0 A.isOpen k he,by rintro rfl; rfl⟩

/-- For a specified class and a specified cycle, the period is a
pairing with a compactly supported closed form. -/
theorem IsRadialGauss.exists_test (h : IsRadialGauss K N)
    (hc : IsCompact K) (hv : Convex ℝ K) (h0 : (0 : V) ∈ interior K)
    (hk : 1 ≤ k) (hkm : k ≤ m) (φ : Module.Dual ℝ (singularGroup k A))
    (z : singularGroup k A) :
    ∃ ψ : GaussTests N A m k, gaussPeriods N A hk hkm φ ψ = φ z := by
  by_cases hz : φ = 0
  · exact ⟨0,by simp [hz]⟩
  have hne := (h.gaussPeriods_eq_zero_iff hc hv h0 hk hkm φ).not.mpr hz
  obtain ⟨ψ,hψ⟩ : ∃ ψ, gaussPeriods N A hk hkm φ ψ ≠ 0 := by
    by_contra! hn
    exact hne (LinearMap.ext hn)
  refine ⟨(φ z / gaussPeriods N A hk hkm φ ψ) • ψ,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hψ]

/-- The only estimate needed for the period bound in
`Energies.Estimates` is the bound on compactly supported tests. -/
theorem IsRadialGauss.period_bound (h : IsRadialGauss K N)
    (hc : IsCompact K) (hv : Convex ℝ K) (h0 : (0 : V) ∈ interior K)
    (hk : 1 ≤ k) (hkm : k ≤ m) (E₀ : Energies (singularGroup k A))
    (hb : ∀ φ, ∀ ψ : GaussTests N A m k, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ x ∈ E₀.K φ, ENNReal.ofReal ((gaussPeriods N A hk hkm φ ψ)^2) ≤ C * x)
    (φ : Module.Dual ℝ (singularGroup k A)) (z : singularGroup k A) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x ∈ E₀.K φ, ENNReal.ofReal ((φ z)^2) ≤ C * x := by
  obtain ⟨ψ,hψ⟩ := h.exists_test hc hv h0 hk hkm φ z
  rw [← hψ]
  exact hb φ ψ

end

end Dar.Vanishing
