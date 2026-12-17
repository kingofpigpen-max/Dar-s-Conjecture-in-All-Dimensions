module

public import Dar.ActionContinuity

@[expose] public section

/-!
# Upper estimates on compact sets of normals

Insert a continuous cutoff between the two compact sets before taking
the limit. This avoids any assumption on the curvature mass of their
frontiers.
-/

open Set Metric ConvexBody Topology Filter MeasureTheory
open scoped RealInnerProductSpace Pointwise
namespace Dar.Boundary.Smoothing
open Competitor

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {s : ℝ}
  {q : U n → ℝ} {ω : U n → Blade n k} {J S T D : Set (U n)}

omit [NeZero n] in
theorem extend_blade (hT : IsCompact T) (hD : IsOpen D) (ht : T ⊆ D)
    (hw : ContinuousOn ω D) :
    ∃ w : U n → Blade n k, Continuous w ∧ EqOn w ω T := by
  obtain ⟨L,hL,hi,hl⟩ := exists_compact_between hT hD ht
  obtain ⟨φ,h₀,h₁,-⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hT.isClosed (disjoint_compl_left_iff_subset.mpr hi)
  refine ⟨L.indicator (fun u => φ u • ω u),continuous_indicator ?_ ?_,?_⟩
  · intro u hu
    have h : φ u = 0 := h₀ hu.2
    exact (congrArg (· • ω u) h).trans (zero_smul ℝ _)
  · rw [hL.isClosed.closure_eq]
    exact φ.continuous.continuousOn.smul (hw.mono hl)
  · intro u hu
    rw [indicator_of_mem (interior_subset (hi hu)),show φ u = 1 from h₁ hu,one_smul]

theorem action_congr (K Y : ConvexBody (E n)) (q : U n → ℝ)
    (hJ : MeasurableSet J) {w : U n → Blade n k} (he : EqOn ω w J) :
    action K Y q J ω = action K Y q J w := by
  apply setIntegral_congr_fun (hJ.preimage measurable_fst)
  intro z hz
  dsimp only
  rw [he (show z.1 ∈ J from hz)]

theorem action_sandwich (hn : 2 ≤ n) (hs : 0 < s)
    (hi : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty)
    (hq : Continuous q) (hp : ∀ u ∈ T, 0 ≤ q u)
    (hJ : MeasurableSet J) (hT : MeasurableSet T) (hw : Continuous ω)
    {φ : U n → ℝ} (hc : Continuous φ) (h₀ : EqOn φ 0 Tᶜ)
    (h₁ : EqOn φ 1 J) (hb : ∀ u, φ u ∈ Icc 0 1) :
    action (Y+s • unitBall n) Y q J ω ≤
      action (Y+s • unitBall n) Y q univ (fun u => φ u • ω u) ∧
    action (Y+s • unitBall n) Y q univ (fun u => φ u • ω u) ≤
      action (Y+s • unitBall n) Y q T ω := by
  have ha := action_integrable hn hs rfl hi hq hw
  have hc' := action_integrable hn hs rfl hi hq (hc.smul hw)
  rw [action,action,action,preimage_univ,setIntegral_univ,
    ← integral_indicator (hJ.preimage measurable_fst),← integral_indicator (hT.preimage measurable_fst)]
  refine ⟨integral_mono_ae (ha.indicator (hJ.preimage measurable_fst)) hc' ?_,integral_mono_ae hc' (ha.indicator (hT.preimage measurable_fst)) ?_⟩
  · filter_upwards [curvature_positive_ae_joint hn hs hi k] with z hz
    by_cases h : z.1 ∈ J
    · rw [indicator_of_mem (mem_preimage.mpr h),show φ z.1 = 1 from h₁ h,one_smul]
    rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' J from h)]
    by_cases ht : z.1 ∈ T
    · exact mul_nonneg (hp _ ht) (hz.2 _)
    rw [show φ z.1 = 0 from h₀ ht,zero_smul,inner_zero_right,mul_zero]
  · filter_upwards [curvature_positive_ae_joint hn hs hi k] with z hz
    by_cases ht : z.1 ∈ T
    · rw [indicator_of_mem (mem_preimage.mpr ht)]
      have hm : ∀ x y : Blade n k, ⟪φ z.1 • x,φ z.1 • y⟫ = φ z.1 * (φ z.1 * ⟪x,y⟫) := by
        intro x y
        exact (real_inner_smul_left ..).trans (congrArg (φ z.1 * ·) (real_inner_smul_right ..))
      rw [map_smul,hm]
      rw [← mul_assoc (φ z.1)]
      have hv : 0 ≤ ⟪curvature Y k z.2 (ω z.1),ω z.1⟫ := hz.2 _
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hv
        ((mul_le_of_le_one_left (hb _).1 (hb _).2).trans (hb _).2)) (hp _ ht)
    rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' T from ht),
      show φ z.1 = 0 from h₀ ht,zero_smul,inner_zero_right,mul_zero]

theorem eventually_action_le {ι : Type*} {l : Filter ι} {X : ι → ConvexBody (E n)}
    (hn : 2 ≤ n) (hk : k ≤ n) (hs : 0 < s)
    (hi : (0 : E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n)))
    (hX : Tendsto X l (𝓝 Y)) (hq : Continuous q) {q' : ι → U n → ℝ}
    (hq' : ∀ i, Continuous (q' i)) (hlim : TendstoUniformly q' q l)
    (hS : IsCompact S) (hT : IsCompact T) (hiS : S ⊆ interior T)
    (hD : IsOpen D) (ht : T ⊆ D) (hw : ContinuousOn ω D)
    (hp : ∀ u ∈ T, 0 ≤ q u) (hp' : ∀ᶠ i in l, ∀ u ∈ T, 0 ≤ q' i u)
    {b : ℝ} (hb : action (Y+s • unitBall n) Y q T ω < b) :
    ∀ᶠ i in l, ∀ J : Set (U n), MeasurableSet J → J ⊆ S →
      action (X i+s • unitBall n) (X i) (q' i) J ω < b := by
  obtain ⟨w,hc,he⟩ := extend_blade hT hD ht hw
  obtain ⟨φ,h₀,h₁,hφ⟩ := exists_continuous_zero_one_of_isClosed isOpen_interior.isClosed_compl
    hS.isClosed (disjoint_compl_left_iff_subset.mpr hiS)
  have h₀' := h₀.mono (compl_subset_compl.mpr (interior_subset (s := T)))
  have hst := hiS.trans interior_subset
  rw [← action_congr _ _ _ hT.measurableSet he] at hb
  have ha := (action_sandwich hn hs ⟨0,hi⟩ hq hp hS.measurableSet hT.measurableSet hc
    φ.continuous h₀' h₁ hφ).2.trans_lt hb
  have hl := (tendsto_action hn hk hs hi hX hq hq' hlim (φ.continuous.smul hc)).eventually
    (gt_mem_nhds ha)
  filter_upwards [hl,hp',Convex.eventually_isOriginConvexBody_of_tendsto
    (hX.add (tendsto_const_nhds (x := s • unitBall n))) hi] with i h hl' hi'
  intro J hJ hj
  rw [← action_congr _ _ _ hJ (he.mono (hj.trans hst))]
  exact (action_sandwich hn hs ⟨0,hi'.zero_mem_interior⟩ (hq' i) hl' hJ hT.measurableSet
    hc φ.continuous h₀' (h₁.mono hj) hφ).1.trans_lt h

end Dar.Boundary.Smoothing
