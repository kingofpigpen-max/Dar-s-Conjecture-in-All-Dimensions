module

public import Dar.RayIntegral

@[expose] public section

/-!
# From surface exceptional sets to volume exceptional sets

The given density is only integrable on compact parts of the normal
domain. A measurable representative is chosen after restriction and
before extension along the rays.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped ContDiff RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}
variable {J : Set (U n)} {A D : Opens (U n)} {W : Set (E n)}

theorem density_model (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n)))
    {g : U n × E n → ℝ} (hJ : IsCompact J) (hg : IntegrableOn g (Prod.fst ⁻¹' J) (joint K)) :
    ∃ d : E n → ℝ, Measurable d ∧ (∀ x, 0 ≤ d x) ∧ Integrable d (surf K) ∧
      ∀ᵐ x ∂surf K, normal K x ∈ J → g (normal K x,x) ≤ d x := by
  have h₀ := (integrable_indicator_iff (hJ.measurableSet.preimage measurable_fst)).mpr hg
  have h₁ := (h₀.comp_aemeasurable (ae_pair hn ⟨0,hi⟩)).abs
  have hm := h₁.aestronglyMeasurable
  let d := hm.mk _
  refine ⟨fun x => ‖d x‖,hm.measurable_mk.norm,fun _ => norm_nonneg _,
    (h₁.congr hm.ae_eq_mk).norm,?_⟩
  filter_upwards [hm.ae_eq_mk] with x hx
  intro hu
  have hdx : |(Prod.fst ⁻¹' J).indicator g (normal K x,x)| = d x := hx
  change _ ≤ ‖d x‖
  rw [← hdx,indicator_of_mem
    (show (normal K x,x) ∈ Prod.fst ⁻¹' J from hu),Real.norm_eq_abs,abs_abs]
  exact le_abs_self _

theorem ray_exception (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) {a b : ℝ} (ha : 0 < a) (hb : a ≤ b)
    {P : E n → Prop} (hp : ∀ᵐ x ∂surf K, P x) :
    ∀ᵐ y ∂volume, y ∈ gaugeBand K a b → P (Boundary.radial K y) := by
  obtain ⟨S,hS,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have h : ∀ᵐ x ∂surf K, x ∈ Sᶜ := by simpa [ae_iff] using hz
  have h' : ∀ᵐ y ∂volume.restrict (gaugeBand K a b), Boundary.radial K y ∈ Sᶜ := by
    apply (gauge_ae_iff hn hi hs he ha hb (p:=fun y => Boundary.radial K y ∈ Sᶜ)
      (hm.compl.preimage (radial_measurable hi))).mpr
    filter_upwards [RadialParameter.base_ae K a b,Measure.quasiMeasurePreserving_fst.ae h]
      with p h₁ h₂
    rwa [radial_smul _ _ (ha.trans_le h₁.2.1),radial_fixed hi h₁.1]
  rw [← ae_restrict_iff' (measurable_band hi a b)]
  exact h'.mono fun _ hy => of_not_not fun h => hy (hS h)

end
end Dar.Boundary.Smoothing
