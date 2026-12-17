module

public import Dar.FormUniformSlope

@[expose] public section

/-!
# The envelope of approximate minimizing curves

The competitors used to bound the infimum need not contain a
minimizer. Test curves may even leave the original class, provided
their limiting values dominate the infimum at every parameter and
give the infimum at the point of contact.
-/

open Filter Set Metric
open scoped Topology

namespace Dar.Forms

noncomputable section

variable {A : Type*} [Nonempty A] (J : ℝ → A → ℝ)

theorem infimum_continuous
    (hb : ∀ p ∈ Icc (0 : ℝ) 1, BddBelow (range (J p)))
    (hd : ∀ p ∈ Icc (0 : ℝ) 1, ∀ a, ContinuousAt (fun s => J s a) p)
    (hc : ∀ p ∈ Icc (0 : ℝ) 1, ∀ c : ℝ, 1 < c →
      ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] p, ∀ a, J p a ≤ c * J s a) :
    ContinuousOn (leastEnergy J) (Icc 0 1) := by
  intro p hp
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have hl : ∀ᶠ c : ℝ in 𝓝[>] 1, c * r < leastEnergy J p :=
      ((continuousAt_id.mul continuousAt_const).eventually
        (gt_mem_nhds (by simpa using hr : (1 : ℝ) * r < leastEnergy J p))).filter_mono
          nhdsWithin_le_nhds
    obtain ⟨c,hcr,hc'⟩ := (hl.and
      (show ∀ᶠ c : ℝ in 𝓝[>] 1, 1 < c from self_mem_nhdsWithin)).exists
    filter_upwards [hc p hp c hc'] with s hs
    have hpos := zero_lt_one.trans hc'
    apply lt_of_lt_of_le ((lt_div_iff₀' hpos).mpr hcr)
    apply le_csInf (range_nonempty (J s))
    rintro _ ⟨a,rfl⟩
    exact (div_le_iff₀' hpos).mpr
      ((csInf_le (hb p hp) (mem_range_self a)).trans (hs a))
  · intro r hr
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := exists_lt_of_csInf_lt (range_nonempty (J p)) hr
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((hd p hp a).eventually (gt_mem_nhds ha))] with s hs hs'
    exact lt_of_le_of_lt (csInf_le (hb s hs) (mem_range_self a)) hs'

structure ApproximateContact (M : ℝ → ℝ) (p : ℝ) where
  curve : ℕ → ℝ → ℝ
  diff : ∀ i s, s ∈ Icc (0 : ℝ) 1 → DifferentiableAt ℝ (curve i) s
  contact : Tendsto (fun i => curve i p) atTop (𝓝 (M p))
  dominate : ∀ s ∈ Icc (0 : ℝ) 1, ∃ L : ℝ, M s ≤ L ∧ Tendsto (fun i => curve i s) atTop (𝓝 L)
  error : ℕ → ℝ
  small : Tendsto error atTop (𝓝 0)
  compare : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] p,
    ∀ i, deriv (curve i) s ≤ error i + ε * curve i p

variable {M : ℝ → ℝ} {p : ℝ}

theorem ApproximateContact.bound (D : ApproximateContact M p)
    (hp : p ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝[>] p, s ∈ Icc (0 : ℝ) 1 → slope M p s < r := by
  have hl : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * M p < r :=
    ((continuousAt_id.mul continuousAt_const).eventually
      (gt_mem_nhds (by simpa using hr : (0 : ℝ) * M p < r))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨ε,hεr,hε⟩ := (hl.and
    (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin)).exists
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhdsWithin_iff.mp (D.compare ε hε)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds p hδ)] with s hs hδs
  intro hs'
  change p < s at hs
  have hsub : Icc p s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hp.1 hs'.2
  obtain ⟨L,hL,ht⟩ := D.dominate s hs'
  have hlim := (ht.sub D.contact).div_const (s-p)
  have he : (L - M p) / (s-p) ≤ 0 + ε * M p := by
    refine le_of_tendsto_of_tendsto hlim (D.small.add (D.contact.const_mul ε)) ?_
    refine Eventually.of_forall fun i => ?_
    have hd (x : ℝ) (hx : x ∈ Icc p s) := D.diff i x (hsub hx)
    obtain ⟨q,hq,hdq⟩ := exists_deriv_eq_slope (D.curve i) hs
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
    have hδq : q ∈ ball p δ := by
      rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hq.1)]
      rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hs)] at hδs
      exact (sub_lt_sub_right hq.2 _).trans hδs
    exact hdq.symm.trans_le (hb ⟨hδq,hsub (Ioo_subset_Icc_self hq)⟩ i)
  rw [slope_def_field]
  rw [zero_add] at he
  exact lt_of_le_of_lt ((div_le_div_of_nonneg_right
    (sub_le_sub hL le_rfl) (sub_nonneg.mpr hs.le)).trans he) hεr

theorem antitone_of_approximate_contact (hc : ContinuousOn M (Icc (0 : ℝ) 1))
    (ha : ∀ p ∈ Icc (0 : ℝ) 1, Nonempty (ApproximateContact M p)) :
    AntitoneOn M (Icc 0 1) := by
  intro u hu v hv huv
  have hsub : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu.1 hv.2
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    (hc.mono hsub) (B := fun _ => M u) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt) ?_ (show v ∈ Icc u v from ⟨huv,le_rfl⟩)
  intro p hp r hr
  have hp' := hsub (Ico_subset_Icc_self hp)
  obtain ⟨D⟩ := ha p hp'
  apply Eventually.frequently
  filter_upwards [D.bound hp' hr,Ioc_mem_nhdsGT hp.2] with s hs hs'
  exact hs (hsub ⟨hp.1.trans hs'.1.le,hs'.2⟩)

end

end Dar.Forms
