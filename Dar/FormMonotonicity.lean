module

public import Dar.FormActionComparison
public import Dar.FormMinimum

@[expose] public section

/-!
# Monotonicity for a class with absolute harmonic minimizers

The class is held fixed as the support function varies. We only
use a separate minimizer at each parameter. No regularity of a
choice of minimizers is required. The level threshold depends only
on the two support functions.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms

noncomputable section

variable {A : Type*} (J : ℝ → A → ℝ)

theorem leastEnergy_local_antitone
    (hc : ∀ p ∈ Icc (0 : ℝ) 1, ∀ c : ℝ, 1 < c →
      ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] p, ∀ a, J p a ≤ c * J s a)
    (hm : ∀ p ∈ Icc (0 : ℝ) 1, ∃ a, (∀ d, J p a ≤ J p d) ∧
      ∃ I : ℝ, HasDerivAt (fun s => J s a) I p ∧ I ≤ 0) :
    AntitoneOn (leastEnergy J) (Icc 0 1) := by
  have hcont : ContinuousOn (leastEnergy J) (Icc 0 1) := by
    intro p hp
    apply tendsto_order.mpr
    constructor
    · intro r hr
      have hl : ∀ᶠ c : ℝ in 𝓝[>] 1, c * r < leastEnergy J p :=
        ((continuousAt_id.mul continuousAt_const).eventually
          (gt_mem_nhds (by simpa using hr : (1 : ℝ) * r < leastEnergy J p))).filter_mono
            nhdsWithin_le_nhds
      obtain ⟨c,hcr,hc'⟩ := (hl.and (show ∀ᶠ c : ℝ in 𝓝[>] 1, 1 < c from self_mem_nhdsWithin)).exists
      filter_upwards [self_mem_nhdsWithin,hc p hp c hc'] with s hs hs'
      obtain ⟨a,ha,_⟩ := hm s hs
      obtain ⟨b,hb,_⟩ := hm p hp
      rw [leastEnergy_eq J ha]
      rw [leastEnergy_eq J hb] at hcr
      exact lt_of_mul_lt_mul_left (hcr.trans_le ((hb a).trans (hs' a)))
        (zero_le_one.trans (le_of_lt hc'))
    · intro r hr
      obtain ⟨a,ha,I,hI,_⟩ := hm p hp
      rw [leastEnergy_eq J ha] at hr
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (hI.continuousAt.eventually (gt_mem_nhds hr))] with s hs hs'
      obtain ⟨b,hb,_⟩ := hm s hs
      rw [leastEnergy_eq J hb]
      exact lt_of_le_of_lt (hb a) hs'
  intro u hu v hv huv
  have hsub : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu.1 hv.2
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    (hcont.mono hsub) (B := fun _ => leastEnergy J u) (B' := fun _ => 0)
    le_rfl continuousOn_const (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt)
    ?_ (show v ∈ Icc u v from ⟨huv,le_rfl⟩)
  intro p hp r hr
  obtain ⟨a,ha,I,hd,hI⟩ := hm p (hsub (Ico_subset_Icc_self hp))
  have hlt : ∀ᶠ s in 𝓝[>] p, slope (fun z => J z a) p s < r :=
    hd.hasDerivWithinAt.limsup_slope_le' (lt_irrefl p) (lt_of_le_of_lt hI hr)
  apply Eventually.frequently
  filter_upwards [hlt,Ioc_mem_nhdsGT hp.2] with s hs hs'
  obtain ⟨d,hd',_⟩ := hm s (hsub ⟨hp.1.trans hs'.1.le,hs'.2⟩)
  rw [slope_def_field,leastEnergy_eq J ha,leastEnergy_eq J hd']
  rw [slope_def_field] at hs
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sub_le_sub (hd' a) le_rfl) (sub_nonneg.mpr hs'.1.le)) hs

namespace Projective.Pole

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [NeZero n] [Fact (finrank ℝ W = n+1+1)]
  (o : Orientation ℝ W (Fin (n+1+1))) {H Z : W → ℝ}

/-- The variational input needed from absolute Hodge theory. -/
def HarmonicMinima (H Z : W → ℝ) (t : ℝ)
    (α : A → RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)) : Prop :=
  ∀ p ∈ Icc (0 : ℝ) 1, ∃ a,
    (∀ d, actionIntegral o H Z t (α a) p ≤ actionIntegral o H Z t (α d) p) ∧
    Absolute o H Z p t (α a) ∧
    (∀ u, t < onSphere (Z-H) u → mextDeriv (α a) u = 0) ∧ Coclosed o H Z p t (α a)

/-- The class may depend on the level but is fixed along the segment. -/
theorem least_action_antitone (hH : Support H) (hZ : Support Z)
    (hr : ∀ u, onSphere (Z-H) u = 0 → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere (Z-H)) u ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t →
    ∀ (A : Type*) (α : A → RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ (k+1)),
      (∀ a, IsSmoothForm (𝓡 (n+1)) 2 (α a)) → HarmonicMinima o H Z t α →
      AntitoneOn (leastEnergy (fun p a => actionIntegral o H Z t (α a) p)) (Icc 0 1) := by
  filter_upwards [harmonic_variation (k := k) o hH hZ hr] with t he
  intro ht A α hα hm
  apply leastEnergy_local_antitone
  · intro p hp c hc
    filter_upwards [action_comparison (k := k) o hH hZ hp ht hc] with s hs
    exact fun a => hs (α a) (hα a)
  · intro p hp
    obtain ⟨a,ha,hb,hd,hc⟩ := hm p hp
    exact ⟨a,ha,he ht p hp (α a) (hα a) hb hd hc⟩

end Projective.Pole

end

end Dar.Forms
