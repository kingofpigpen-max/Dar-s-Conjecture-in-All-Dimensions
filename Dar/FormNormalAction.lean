module

public import Dar.FormNormalCutoff

@[expose] public section

/-!
# Normal fields and the action on closed spherical levels

At the center of a projective chart the tangent vectors are the
horizontal vectors of the chosen frame. Restriction of an ambient
alternating form to these vectors thus gives the integrand of the
spherical action. The estimates include the boundary level on the
larger side and require no assumption on its measure.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective.Pole

open Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)]
  (o : Orientation ℝ W (Fin (n+1+1))) {A : Opens (RadialSphere W)}
  {H Z : W → ℝ} {t p : ℝ}

def normalDensity (F B : W → ℝ) (v : RadialSphere W → ⋀[ℝ]^(k+1) W)
    (u : RadialSphere W) : ℝ :=
  let ξ := (alternatingFormEquiv W (k+1) (v u)).compContinuousLinearMap (horizontal o u)
  onSphere F u ^ (k+2) * weightedPair (EuclideanSpace.basisFun (Fin (n+1)) ℝ)
    (hessian (B ∘ lift o u) 0) ξ ξ

variable (hH : Support H) (hZ : Support Z) (ht : 0 < t)
    (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A)
    (η : closedForms (𝓡 (n+1)) A (k+1))

theorem normalDensity_eq {u : RadialSphere W} (hu : t ≤ onSphere (Z-H) u) :
    normalDensity o (Z-H) (H + p • (Z-H)) (normalVector η) u =
      energy o H Z (cutoff (hH.difference hZ) ht hA η).val u p := by
  unfold normalDensity energy
  rw [← read_cutoff (hH.difference hZ) ht hA o η hu]
  rfl

variable [MeasurableSpace W] [BorelSpace W] {S : Set (RadialSphere W)}

def normalAction (F B : W → ℝ) (S : Set (RadialSphere W))
    (v : RadialSphere W → ⋀[ℝ]^(k+1) W) : ℝ :=
  ∫ u in S, normalDensity o F B v u ∂(roundMeasure W n)

theorem normalAction_eq (hs : MeasurableSet S) (hi : ∀ u ∈ S, t ≤ onSphere (Z-H) u) :
    normalAction o (Z-H) (H + p • (Z-H)) S (normalVector η) =
      ∫ u in S, energy o H Z (cutoff (hH.difference hZ) ht hA η).val u p
        ∂(roundMeasure W n) :=
  setIntegral_congr_fun hs fun u hu => normalDensity_eq o hH hZ ht hA η (hi u hu)

include hH hZ ht hA in
theorem normalAction_nonneg (hp : p ∈ Icc (0 : ℝ) 1)
    (hs : MeasurableSet S) (hi : ∀ u ∈ S, t ≤ onSphere (Z-H) u) :
    0 ≤ normalAction o (Z-H) (H + p • (Z-H)) S (normalVector η) := by
  rw [normalAction_eq o hH hZ ht hA η hs hi]
  exact setIntegral_nonneg hs fun u hu => energy_nonneg o hH hZ hp u (ht.trans_le (hi u hu))

theorem normalAction_le (hp : p ∈ Icc (0 : ℝ) 1)
    (hs : MeasurableSet S) (hi : ∀ u ∈ S, t < onSphere (Z-H) u) :
    normalAction o (Z-H) (H + p • (Z-H)) S (normalVector η) ≤
      actionIntegral o H Z t (cutoff (hH.difference hZ) ht hA η).val p := by
  rw [normalAction_eq o hH hZ ht hA η hs fun u hu => (hi u hu).le]
  have hf := ((hH.difference hZ).onSphere_smooth (n := n)).continuous
  refine setIntegral_mono_set
    (energy_integrable o hH hZ hp ht (cutoff (hH.difference hZ) ht hA η).prop)
    ?_ (Eventually.of_forall hi)
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const hf.measurable)]
    with u hu
  exact energy_nonneg o hH hZ hp u (ht.trans hu)

theorem le_normalAction (hp : p ∈ Icc (0 : ℝ) 1) :
    actionIntegral o H Z t (cutoff (hH.difference hZ) ht hA η).val p ≤
      normalAction o (Z-H) (H + p • (Z-H)) {u | t ≤ onSphere (Z-H) u} (normalVector η) := by
  have hf := ((hH.difference hZ).onSphere_smooth (n := n)).continuous
  have hs : MeasurableSet {u | t ≤ onSphere (Z-H) u} :=
    measurableSet_le measurable_const hf.measurable
  rw [normalAction_eq o hH hZ ht hA η hs fun _ hu => hu]
  have hi := energy_integrable o hH hZ hp (half_pos ht) (cutoff (hH.difference hZ) ht hA η).prop
  refine setIntegral_mono_set (hi.mono_set (fun _ hu =>
    (half_lt_self ht).trans_le hu)) ?_ (Eventually.of_forall fun u hu =>
      (show t < onSphere (Z-H) u from hu).le)
  filter_upwards [ae_restrict_mem hs] with u hu
  exact energy_nonneg o hH hZ hp u (ht.trans_le hu)

end

end Dar.Forms.Projective.Pole
