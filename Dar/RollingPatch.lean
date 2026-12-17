module

public import Dar.RollingSector

@[expose] public section

/-!
# Restricting the parallel boundary to the strict contact set

On the strict contact set the parallel boundary of the intersection
agrees, up to a null set, with the parallel displacement of the part
of the second boundary lying inside the first body.
-/

open MeasureTheory Set ConvexBody
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary
open Competitor

variable {n : ℕ} [NeZero n] {K L C X Y : ConvexBody (E n)}
  {A B : Set (U n × E n)} {μ : Measure (U n × E n)}

/-- Comparison on a common part of two normal bundles. The normals
of the second body are unique outside a set of zero boundary area. -/
theorem joint_restrict_le (hn : 2 ≤ n)
    (hX : (interior (X : Set (E n))).Nonempty) (hY : (interior (Y : Set (E n))).Nonempty)
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hle : ∀ᵐ x ∂surf X, (normal X x,x) ∈ A →
      (normal X x,x) ∈ bundle Y ∧ (normal X x,x) ∈ B) :
    (joint X).restrict A ≤ (joint Y).restrict B := by
  have he : ∀ᵐ x ∂(μHE[n-1] : Measure (E n)), x ∈ frontier (X : Set (E n)) →
      (normal X x,x) ∈ A → (normal X x,x) ∈ bundle Y ∧ (normal X x,x) ∈ B :=
    (ae_restrict_iff' isClosed_frontier.measurableSet).mp hle
  have hu : ∀ᵐ x ∂(μHE[n-1] : Measure (E n)), x ∈ frontier (Y : Set (E n)) →
      ∃! u : U n, Y.IsOuterNormal x u.val :=
    (ae_restrict_iff' isClosed_frontier.measurableSet).mp (ae_unique hn hY)
  apply Measure.le_iff.mpr
  intro S hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, joint, joint,
    Measure.map_apply_of_aemeasurable (ae_pair hn hX) (hs.inter ha),
    Measure.map_apply_of_aemeasurable (ae_pair hn hY) (hs.inter hb), surf, surf,
    Measure.restrict_apply' isClosed_frontier.measurableSet,
    Measure.restrict_apply' isClosed_frontier.measurableSet]
  apply measure_mono_ae
  filter_upwards [he,hu] with x hx hx'
  rintro ⟨⟨hm,ha'⟩,hf⟩
  obtain ⟨hy,hb'⟩ := hx hf ha'
  have hn' := mem_bundle_iff.mp hy
  have hf' := hn'.mem_frontier
  have heq := (hx' hf').unique (normal_spec hY hf') hn'
  refine ⟨?_,hf'⟩
  change (normal Y x,x) ∈ S ∩ B
  rw [heq]
  exact ⟨hm,hb'⟩

/-- Any submeasure of the first boundary carried by the second
normal bundle is also a submeasure of the second boundary. -/
theorem le_joint_of_bundle (hn : 2 ≤ n)
    (hX : (interior (X : Set (E n))).Nonempty) (hY : (interior (Y : Set (E n))).Nonempty)
    (hm : μ ≤ joint X) (hb : ∀ᵐ z ∂μ, z ∈ bundle Y) : μ ≤ joint Y := by
  have h := joint_restrict_le hn hX hY (bundle_closed Y).measurableSet MeasurableSet.univ
    (Filter.Eventually.of_forall fun _ hx => ⟨hx,mem_univ _⟩)
  rw [Measure.restrict_univ] at h
  rw [← Measure.restrict_eq_self_of_ae_mem hb]
  exact (Measure.restrict_mono Subset.rfl hm).trans h

/-- Normal bundle identity for the two parallel bodies. -/
theorem joint_parallel_sector (hn : 2 ≤ n) (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hC : (interior (C : Set (E n))).Nonempty)
    (hb : ∃ (s : ℝ) (Y : ConvexBody (E n)), 0 < s ∧ L = Y + s • unitBall n)
    {t : ℝ} (ht : 0 ≤ t) :
    (joint (C + t • unitBall n)).restrict (Prod.fst ⁻¹' sectorL K L C) =
      (joint (L + t • unitBall n)).restrict (patch K t) := by
  have hL := hC.mono (interior_mono (hi.subset.trans inter_subset_right))
  have hct := hC.mono (interior_mono (parallel_subset C t))
  have hlt := hL.mono (interior_mono (parallel_subset L t))
  have hsec : MeasurableSet ((Prod.fst : U n × E n → U n) ⁻¹' sectorL K L C) :=
    measurable_fst (measurable_sectorL K L C)
  have hpat := measurable_patch K t
  apply le_antisymm
  · apply joint_restrict_le hn hct hlt hsec hpat
    have he : ∀ᵐ x ∂surf (C+t • unitBall n), x ∉ offset L t '' seam K L C := by
      apply ae_mono (show surf (C+t • unitBall n) ≤ (μHE[n-1] : Measure (E n))
        from Measure.restrict_le_self)
      change ∀ᵐ x ∂(μHE[n-1] : Measure (E n)), x ∉ offset L t '' seam K L C
      simpa only [ae_iff,not_not,ofPred_mem_eq] using offset_seam_null hn hi hC hb t
    filter_upwards [ae_frontier (C+t • unitBall n),he] with x hf hx hu
    exact from_sector hi hL hb ht (mem_bundle_iff.mpr (normal_spec hct hf)) hu hx
  · apply joint_restrict_le hn hlt hct hpat hsec
    filter_upwards [ae_frontier (L+t • unitBall n)] with x hf hx
    exact from_patch hi ht (mem_bundle_iff.mpr (normal_spec hlt hf)) hx

omit [NeZero n] in
private theorem parallel_zero (X : ConvexBody (E n)) : X + (0:ℝ) • unitBall n = X := by
  apply ConvexBody.ext
  rw [coe_add,coe_smul,zero_smul_set (unitBall n).nonempty,add_zero]

theorem joint_sector (hn : 2 ≤ n) (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hC : (interior (C : Set (E n))).Nonempty)
    (hb : ∃ (s : ℝ) (Y : ConvexBody (E n)), 0 < s ∧ L = Y + s • unitBall n) :
    (joint C).restrict (Prod.fst ⁻¹' sectorL K L C) =
      (joint L).restrict (Prod.snd ⁻¹' interior (K : Set (E n))) := by
  have h := joint_parallel_sector hn hi hC hb (show (0 : ℝ) ≤ 0 from le_rfl)
  simp only [parallel_zero, patch, zero_smul, sub_zero] at h
  exact h

namespace RegularPair
open Perturbed

variable {K₀ L₀ : ConvexBody (E n)} {w ε : ℝ} (P : RegularPair w ε K₀ L₀)

theorem contact_le_left (hn : 2 ≤ n) : P.ρ ≤ joint P.K := by
  apply le_joint_of_bundle hn ⟨0,P.contacts.inside⟩ ⟨0,P.originK⟩
  · rw [P.split]
    exact Measure.le_add_right le_rfl
  · exact (P.contact_left_bundle hn).mono fun _ h => h.2

theorem contact_le_right (hn : 2 ≤ n) : P.ξ ≤ joint P.L := by
  apply le_joint_of_bundle hn ⟨0,P.contacts.inside⟩ ⟨0,P.originL⟩
  · rw [P.split]
    exact Measure.le_add_left le_rfl
  · exact (P.contact_right_bundle hn).mono fun _ h => h.2

/-- The first contact measure has no mass on the strict contact set
of the second summand. -/
theorem contact_zero (hn : 2 ≤ n) :
    P.ρ.restrict (Prod.fst ⁻¹' sectorL P.K P.L P.C) = 0 := by
  apply Measure.restrict_eq_zero.mpr
  have h : ∀ᵐ z ∂P.ρ, z ∉ Prod.fst ⁻¹' sectorL P.K P.L P.C := by
    filter_upwards [P.contact_left_bundle hn] with z hz h
    exact h.1.ne (hz.1.2.symm.trans hz.2.2)
  simpa only [ae_iff, not_not, ofPred_mem_eq] using h

theorem right_ball (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε) :
    ∃ (s : ℝ) (Y : ConvexBody (E n)), 0 < s ∧ P.L = Y + s • unitBall n := by
  cases n with
  | zero => omega
  | succ j => exact (P.minimum.ball_summands (by omega) hw hw' hε).2

theorem left_ball (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε) :
    ∃ (s : ℝ) (Y : ConvexBody (E n)), 0 < s ∧ P.K = Y + s • unitBall n := by
  cases n with
  | zero => omega
  | succ j => exact (P.minimum.ball_summands (by omega) hw hw' hε).1

theorem parallel_sector (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε)
    {t : ℝ} (ht : 0 ≤ t) :
    (joint (P.C + t • unitBall n)).restrict (Prod.fst ⁻¹' sectorL P.K P.L P.C) =
      (joint (P.L + t • unitBall n)).restrict (patch P.K t) :=
  joint_parallel_sector hn P.inter ⟨0,P.contacts.inside⟩ (P.right_ball hn hw hw' hε) ht

/-- On the strict contact set the second contact measure equals the
boundary area of L inside K, with the normal retained. -/
theorem contact_full (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε) :
    P.ξ.restrict (Prod.fst ⁻¹' sectorL P.K P.L P.C) =
      (joint P.L).restrict (Prod.snd ⁻¹' interior (P.K : Set (E n))) := by
  have h := joint_sector hn P.inter ⟨0,P.contacts.inside⟩ (P.right_ball hn hw hw' hε)
  rwa [P.split, Measure.restrict_add, P.contact_zero hn, zero_add] at h

end RegularPair
end Dar.Boundary
