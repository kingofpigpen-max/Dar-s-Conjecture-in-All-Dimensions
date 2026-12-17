module

public import Dar.FormOperator
public import Dar.FormNormalMinimum

@[expose] public section

/-!
# The differential system for a normal domain

Every extended representative is closed on the open level. Therefore
the same system and the same regularization work for every period
class on the original domain.
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {A : Opens (RadialSphere W)} {H Z F : W → ℝ} {t p : ℝ}

omit [FiniteDimensional ℝ W] in
theorem cutoff_near (hF : Defining F) (ht : 0 < t) (hA : ∀ u, 0 < onSphere F u → u ∈ A)
    (η : closedForms (𝓡 (n+1)) A (k+1)) (ha : Nonempty A)
    {u : RadialSphere W} (hu : t < onSphere F u) :
    ∀ᶠ v in 𝓝 u, (cutoff hF ht hA η).val v =
      mpullback (𝓡 (n+1)) (𝓡 (n+1)) (localProjection (Classical.choice ha)) η.val.val v := by
  rw [cutoff,dite_eq_left ha]
  have hf := (hF.onSphere_smooth (n := n)).continuous
  filter_upwards [(isOpen_lt continuous_const hf).mem_nhds hu] with v hv
  change levelCutoff F t v • _ = _
  rw [levelCutoff_one ht (le_of_lt hv),one_smul]

theorem cutoff_closed (hF : Defining F) (ht : 0 < t) (hA : ∀ u, 0 < onSphere F u → u ∈ A)
    (η : closedForms (𝓡 (n+1)) A (k+1)) :
    HasD (k := k+1) o F t (cutoff hF ht hA η) 0 := by
  intro u hu
  rw [map_zero]
  have ha : Nonempty A := ⟨⟨u,hA u (ht.trans hu)⟩⟩
  apply pull_closed o u (cutoff hF ht hA η).prop
  rw [mextDeriv_congr_of_eventuallyEq (cutoff_near hF ht hA η ha hu)]
  have hj := localProjection_smooth (n := n) (Classical.choice ha) (hA u (ht.trans hu))
  have hη : IsSmoothForm (𝓡 (n+1)) ∞ η.val.val := η.val.isSmoothForm
  have he := mpullback_mextDeriv_at (hj.of_le (m := 2) (by simp))
    ((hη.of_le (m := 1) (by simp)).contMDiff _)
  have hz : mextDeriv η.val.val = 0 := (mem_closedForms _ _).mp η.prop
  rw [← he,hz,mpullback_zero]
  rfl

variable [MeasurableSpace W] [BorelSpace W] [NeZero n]
  (hH : Support H) (hZ : Support Z) (ht : 0 < t)
  (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A)
  (hp : p ∈ Icc (0 : ℝ) 1) (hg : ∀ u, onSphere (Z-H) u = t → GoodLevel o H Z p u)

def normalSystem (k : ℕ) (hH : Support H) (hZ : Support Z) (ht : 0 < t)
    (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A) (hp : p ∈ Icc (0 : ℝ) 1)
    (hg : ∀ u, onSphere (Z-H) u = t → GoodLevel o H Z p u) :=
  operator o hH hZ hp ht hg (exactCutoffs (n := n) k hH hZ ht hA)

def normalGraph (η : closedForms (𝓡 (n+1)) A (k+1))
    (J : (normalSystem o k hH hZ ht hA hp hg).Smoothing) :
    NormalGraph o hH hZ ht hA η hp where
  G := (testSpace o hH hZ hp ht (exactCutoffs (n := n) k hH hZ ht hA)).Space
  data := graphData o _ hH hZ hp ht hg _ (by
    intro b hb
    rcases hb with rfl | ⟨ξ,_,rfl⟩
    · exact cutoff_closed o (hH.difference hZ) ht hA η
    · exact cutoff_closed o (hH.difference hZ) ht hA ξ) J

theorem normal_estimate_of_smoothing
    (hr : ∀ u, onSphere (Z-H) u = 0 → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere (Z-H)) u ≠ 0)
    (hj : ∀ᶠ t : ℝ in 𝓝 0, ∀ ht : 0 < t, ∀ p (hp : p ∈ Icc (0 : ℝ) 1),
      ∀ hg : ∀ u, onSphere (Z-H) u = t → GoodLevel o H Z p u,
        Nonempty (normalSystem o k hH hZ ht hA hp hg).Smoothing)
    {S : Set (RadialSphere W)} (hs : IsCompact S)
    (hi : ∀ u ∈ S, 0 < onSphere (Z-H) u) :
    ∃ T : Set (RadialSphere W), IsCompact T ∧ S ⊆ T ∧
      (∀ u ∈ T, 0 < onSphere (Z-H) u) ∧
      ∀ η : closedForms (𝓡 (n+1)) A (k+1),
        normalMinimum o (Z-H) Z S (periodMap A n k η) ≤
          ENNReal.ofReal (normalAction o (Z-H) H T (normalVector η)) := by
  refine normal_compact_estimate o hH hZ hA hr ?_ hs hi
  filter_upwards [good_levels o hH hZ hr,hj] with t hl hs'
  intro ht η p hp
  obtain ⟨J⟩ := hs' ht p hp (hl p hp)
  exact ⟨normalGraph o hH hZ ht hA hp (hl p hp) η J⟩

end

end Dar.Forms.Projective.Pole
