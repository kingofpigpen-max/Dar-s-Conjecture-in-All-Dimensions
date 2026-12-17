module

public import Dar.FormNormalAction

@[expose] public section

/-!
# Infima in a prescribed period class

Take the variations on a positive superlevel to be the cutoffs of
exact forms on the original normal domain. The larger compact set on
the right depends only on the chosen compact set on the left. In
particular it is independent of the class and its representative.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal

namespace Dar.Forms.Projective.Pole

open Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [Fact (finrank ℝ W = n+1+1)]
  (o : Orientation ℝ W (Fin (n+1+1))) {A : Opens (RadialSphere W)}
  {H Z : W → ℝ} {t p : ℝ}
  (hH : Support H) (hZ : Support Z) (ht : 0 < t)
  (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A)
  (η : closedForms (𝓡 (n+1)) A (k+1))

abbrev periodMap (A : Opens (RadialSphere W)) (n k : ℕ) [Fact (finrank ℝ W = n+1+1)] :=
  periods (𝓡 (n+1)) A (Nat.succ_pos k)

def exactCutoffs (k : ℕ) (hH : Support H) (hZ : Support Z) (ht : 0 < t)
    (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A) : Submodule ℝ (sections W n k) :=
  (LinearMap.ker (periodMap A n k)).map (cutoff (hH.difference hZ) ht hA)

def normalMinimum (F B : W → ℝ) (S : Set (RadialSphere W))
    (φ : Module.Dual ℝ (singularGroup (k+1) A)) : ℝ≥0∞ :=
  ⨅ ξ : {ξ : closedForms (𝓡 (n+1)) A (k+1) // periodMap A n k ξ = φ},
    ENNReal.ofReal (normalAction o F B S (normalVector ξ.val))

def cutoffMinimum (hH : Support H) (hZ : Support Z) (ht : 0 < t)
    (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A)
    (η : closedForms (𝓡 (n+1)) A (k+1)) : ℝ → ℝ :=
  classInfimum o H Z t (cutoff (hH.difference hZ) ht hA η) (exactCutoffs k hH hZ ht hA)

set_option maxHeartbeats 800000 in
theorem normalMinimum_le {S : Set (RadialSphere W)} (hs : MeasurableSet S)
    (hi : ∀ u ∈ S, t < onSphere (Z-H) u) :
    normalMinimum o (Z-H) Z S (periodMap A n k η) ≤
      ENNReal.ofReal (cutoffMinimum o hH hZ ht hA η 1) := by
  let e := cutoff (n := n) (k := k) (hH.difference hZ) ht hA
  let R := exactCutoffs (n := n) k hH hZ ht hA
  let f : R → ℝ := fun b => actionIntegral o H Z t (e η+b.val).val 1
  change _ ≤ ENNReal.ofReal (⨅ b, f b)
  rw [ENNReal.ofReal_iInf]
  refine le_iInf fun b => ?_
  obtain ⟨ξ,hξ,he⟩ := b.prop
  have hper : periodMap A n k (η + ξ) = periodMap A n k η := by
    rw [map_add,LinearMap.mem_ker.mp hξ,add_zero]
  refine (iInf_le _ ⟨η + ξ,hper⟩).trans (ENNReal.ofReal_le_ofReal ?_)
  have hi' := normalAction_le o hH hZ ht hA (η + ξ) (right_mem_Icc.mpr zero_le_one) hs hi
  have hZ' : H + (1 : ℝ) • (Z-H) = Z := by rw [one_smul]; abel
  rw [hZ',map_add,he] at hi'
  exact hi'

theorem cutoffMinimum_le :
    cutoffMinimum o hH hZ ht hA η 0 ≤
      normalAction o (Z-H) H {u | t ≤ onSphere (Z-H) u} (normalVector η) := by
  let e := cutoff (n := n) (k := k) (hH.difference hZ) ht hA
  let R := exactCutoffs (n := n) k hH hZ ht hA
  let f : R → ℝ := fun b => actionIntegral o H Z t (e η+b.val).val 0
  have hb : BddBelow (range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨b,rfl⟩
    exact action_nonneg o hH hZ (left_mem_Icc.mpr zero_le_one) ht
  refine (ciInf_le hb (0 : R)).trans ?_
  have hi := le_normalAction o hH hZ ht hA η (left_mem_Icc.mpr zero_le_one)
  simp only [zero_smul,add_zero] at hi
  simpa only [f,Submodule.coe_zero,add_zero] using hi

/-- The residual Hilbert space may vary with both level and metric. -/
structure NormalGraph (hH : Support H) (hZ : Support Z) (ht : 0 < t)
    (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A)
    (η : closedForms (𝓡 (n+1)) A (k+1)) (hp : p ∈ Icc (0 : ℝ) 1) where
  G : Type
  [group : NormedAddCommGroup G]
  [product : InnerProductSpace ℝ G]
  [complete : CompleteSpace G]
  data : GraphData o hH hZ ht hp (cutoff (hH.difference hZ) ht hA η)
    (exactCutoffs k hH hZ ht hA) G

attribute [instance] NormalGraph.group NormalGraph.product NormalGraph.complete

variable [NeZero n]

theorem antitone_cutoff
    (hr : ∀ u, onSphere (Z-H) u = 0 → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere (Z-H)) u ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ ht : 0 < t, ∀ η : closedForms (𝓡 (n+1)) A (k+1),
    (∀ p (hp : p ∈ Icc (0 : ℝ) 1), Nonempty (NormalGraph o hH hZ ht hA η hp)) →
    AntitoneOn (cutoffMinimum o hH hZ ht hA η) (Icc 0 1) := by
  filter_upwards [antitone_of_approximation (k := k) o hH hZ hr] with t he
  intro ht η h
  let a := cutoff (hH.difference hZ) ht hA η
  let R := exactCutoffs (n := n) k hH hZ ht hA
  apply he ht R (fun b => (a+b.val).val) (fun b => (a+b.val).prop)
  intro p hp
  obtain ⟨D⟩ := h p hp
  exact approximation_of_graph o hH hZ ht hp a R D.data


theorem normal_compact_estimate
    (hr : ∀ u, onSphere (Z-H) u = 0 → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere (Z-H)) u ≠ 0)
    (hg : ∀ᶠ t : ℝ in 𝓝 0, ∀ ht : 0 < t, ∀ η : closedForms (𝓡 (n+1)) A (k+1),
      ∀ p (hp : p ∈ Icc (0 : ℝ) 1), Nonempty (NormalGraph o hH hZ ht hA η hp))
    {S : Set (RadialSphere W)} (hs : IsCompact S)
    (hi : ∀ u ∈ S, 0 < onSphere (Z-H) u) :
    ∃ T : Set (RadialSphere W), IsCompact T ∧ S ⊆ T ∧
      (∀ u ∈ T, 0 < onSphere (Z-H) u) ∧
      ∀ η : closedForms (𝓡 (n+1)) A (k+1),
        normalMinimum o (Z-H) Z S (periodMap A n k η) ≤
          ENNReal.ofReal (normalAction o (Z-H) H T (normalVector η)) := by
  have hf := ((hH.difference hZ).onSphere_smooth (n := n)).continuous
  have hm : ∀ᶠ t : ℝ in 𝓝 0, ∀ u ∈ S, t < onSphere (Z-H) u := by
    by_cases he : S.Nonempty
    · obtain ⟨v,hv,hmin⟩ := hs.exists_isMinOn he hf.continuousOn
      filter_upwards [gt_mem_nhds (hi v hv)] with t ht u hu
      exact lt_of_lt_of_le ht (hmin hu)
    · exact Eventually.of_forall fun _ u hu => (he ⟨u,hu⟩).elim
  have ha := antitone_cutoff (k := k) o hH hZ hA hr
  obtain ⟨t,⟨⟨hc,hd⟩,he⟩,ht⟩ := ((((hm.and hg).and ha).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  change 0 < t at ht
  refine ⟨{u | t ≤ onSphere (Z-H) u},(isClosed_le continuous_const hf).isCompact,
    fun u hu => (hc u hu).le,fun _ hu => ht.trans_le hu,?_⟩
  intro ξ
  have hmono := he ht ξ (hd ht ξ) (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one
  exact (normalMinimum_le o hH hZ ht hA ξ hs.measurableSet hc).trans
    (ENNReal.ofReal_le_ofReal (hmono.trans (cutoffMinimum_le o hH hZ ht hA ξ)))

end

end Dar.Forms.Projective.Pole
