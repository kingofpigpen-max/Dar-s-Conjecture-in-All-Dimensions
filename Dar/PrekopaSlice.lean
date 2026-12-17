module

public import Dar.PrekopaMarginal

@[expose] public section

/-!
# Calculus for compactly supported slice integrals

Both the function and each directional derivative vanish outside
the same bounded open set. A single compact interval in the fiber
therefore suffices for differentiation at every base point.
-/

open Set Filter Topology MeasureTheory

namespace Dar.Prekopa

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set (X × ℝ)} {f g : X × ℝ → F}

theorem slice_interval (ho : IsOpen O) (hc : Convex ℝ O) (hk : IsCompact (closure O))
    {x : X} (hx : x ∈ Prod.fst '' O) :
    ∃ a b, a < b ∧ ∀ t, (x,t) ∈ O ↔ t ∈ Ioo (a : ℝ) b := by
  let S := {t | (x,t) ∈ O}
  have hs : S.Nonempty := by
    obtain ⟨⟨y,t⟩,h,rfl⟩ := hx
    exact ⟨t,h⟩
  have hso : IsOpen S := ho.preimage (continuous_const.prodMk continuous_id)
  have hsc : Convex ℝ S := by
    intro r hr t ht a b ha hb hab
    have h := hc (show (x,r) ∈ O from hr) (show (x,t) ∈ O from ht) ha hb hab
    change (a • x + b • x,a • r + b • t) ∈ O at h
    rw [← add_smul,hab,one_smul] at h
    exact h
  have hsub : S ⊆ Prod.snd '' closure O := fun t ht => ⟨(x,t),subset_closure ht,rfl⟩
  have hp := hk.image continuous_snd
  have hlo := hp.bddBelow.mono hsub
  have hhi := hp.bddAbove.mono hsub
  have he : S = Ioo (sInf S) (sSup S) := by
    refine Subset.antisymm ?_ ((hsc.isConnected hs).Ioo_csInf_csSup_subset hlo hhi)
    simpa only [hso.interior_eq,interior_Icc] using
      interior_mono (subset_Icc_csInf_csSup hlo hhi)
  exact ⟨_,_,nonempty_Ioo.mp (he ▸ hs),fun t => congrArg (t ∈ ·) he |>.to_iff⟩

noncomputable def slice (f : X × ℝ → F) (x : X) := ∫ t : ℝ, f (x,t)

omit [NormedSpace ℝ X] in
private theorem slice_formula (hz : ∀ p, p ∉ O → f p = 0) (x : X) :
    slice f x = ∫ t in Prod.snd '' closure O, f (x,t) := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => hz (x,t) ?_)).symm
  exact fun h => ht ⟨(x,t),subset_closure h,rfl⟩

theorem slice_continuous [FiniteDimensional ℝ X] (hk : IsCompact (closure O))
    (hf : Continuous f) (hz : ∀ p, p ∉ O → f p = 0) : Continuous (slice f) := by
  unfold slice
  have he := funext (slice_formula hz)
  rw [show (fun x => ∫ t, f (x,t)) = _ from he]
  exact continuous_parametric_integral_of_continuous
    (f := fun x t => f (x,t)) hf (hk.image continuous_snd)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem slice_zero (hz : ∀ p, p ∉ O → f p = 0) {x : X} (hx : x ∉ Prod.fst '' O) :
    slice f x = 0 := by
  have he (t : ℝ) : f (x,t) = 0 := hz (x,t) (fun h => hx ⟨(x,t),h,rfl⟩)
  simp [slice,he]

theorem slice_deriv (hk : IsCompact (closure O)) (hf : Continuous f) (hg : Continuous g)
    (hfz : ∀ p, p ∉ O → f p = 0) (hgz : ∀ p, p ∉ O → g p = 0)
    (x d : X) (s : ℝ)
    (hd : ∀ t r : ℝ, HasDerivAt (fun q => f (x + q • d,t)) (g (x + r • d,t)) r) :
    HasDerivAt (fun q => slice f (x + q • d)) (slice g (x + s • d)) s := by
  let S := Prod.snd '' closure O
  have hs : IsCompact S := hk.image continuous_snd
  let μ := volume.restrict S
  have hm : IsFiniteMeasure μ := by
    exact ⟨by rw [Measure.restrict_apply_univ]; exact hs.measure_lt_top⟩
  obtain ⟨c,hc⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  have hcf (r : ℝ) : Continuous (fun t : ℝ => f (x+r • d,t)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hcg (r : ℝ) : Continuous (fun t : ℝ => g (x+r • d,t)) :=
    hg.comp (continuous_const.prodMk continuous_id)
  have hb : ∀ᵐ t ∂μ, ∀ r ∈ (univ : Set ℝ), ‖g (x+r • d,t)‖ ≤ |c| := by
    filter_upwards with t r _
    by_cases h : (x+r • d,t) ∈ O
    · exact (hc _ (subset_closure h)).trans (le_abs_self _)
    rw [hgz _ h,norm_zero]
    exact abs_nonneg _
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun r t => f (x+r • d,t)) (F' := fun r t => g (x+r • d,t))
    (bound := fun _ => |c|) (x₀ := s) (s := univ) univ_mem
    (Eventually.of_forall fun r => (hcf r).aestronglyMeasurable)
    ((hcf s).continuousOn.integrableOn_compact hs) (hcg s).aestronglyMeasurable hb
    (integrable_const _) (Eventually.of_forall fun t r _ => hd t r)
  simp_rw [slice_formula hfz,slice_formula hgz]
  exact hi.2

end Dar.Prekopa
