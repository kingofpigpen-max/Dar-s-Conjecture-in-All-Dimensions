module

public import Dar.BoundaryVariation
public import Dar.BoundaryShift
public import Dar.PerturbedCompare

@[expose] public section

/-!
# An upper comparison for the enlarged sum

An offset e in the ball of radius s satisfies ⟪e,u⟫ ≤ s. Equality
forces e = s u. A compactness argument therefore absorbs the error
introduced by replacing e by s u at the cost of an arbitrarily small
decrease in the test speed.
-/

open MeasureTheory Set Metric ConvexBody Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary
open Competitor Perturbed

variable {n : ℕ} {K L : ConvexBody (E n)} {F G H : U n × E n → ℝ}

/-- Shift the point of evaluation back along the normal and decrease
the speed by r, keeping the speed nonnegative. -/
noncomputable def trim (H : U n × E n → ℝ) (s r : ℝ) (z : U n × E n) : ℝ :=
  max (H (z.1, z.2 - s • z.1.val) - r) 0

theorem Test.trim (hH : Test H) (s r : ℝ) : Test (Boundary.trim H s r) := by
  refine ⟨?_, fun z => le_max_right _ _, ?_⟩
  · unfold Boundary.trim
    have hc := hH.cont
    fun_prop
  intro u
  have hc : ConvexOn ℝ univ (fun x => H (u, x - s • u.val) - r) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have h := (hH.convex u).2 (mem_univ (x - s • u.val)) (mem_univ (y - s • u.val)) ha hb hab
    have he : a • (x - s • u.val) + b • (y - s • u.val) =
        a • x + b • y - s • u.val := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ←add_smul, hab, one_smul]
    rw [he] at h
    simp only [smul_eq_mul] at h ⊢
    linarith only [h, congrArg (fun z => z * r) hab]
  exact hc.sup (convexOn_const 0 convex_univ)

private theorem strict_offset (u : U n) {s : ℝ} {e : E n} (he : ‖e‖ ≤ s)
    (hne : e ≠ s • u.val) : ⟪e, u.val⟫ < s := by
  have hs := (norm_nonneg e).trans he
  have h := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs,
    mem_sphere_zero_iff_norm.mp u.property, mul_one] at h
  by_contra! hu
  linarith only [h, mul_le_mul_of_nonneg_left hu hs, pow_le_pow_left₀ (norm_nonneg e) he 2]

private theorem offset_comparison (D : ConvexBody (E n)) (hH : Test H)
    (s : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ (u : U n) (z : E n), z ∈ D → ∀ e : E n, ‖e‖ ≤ s →
      ⟪e,u.val⟫ + t * (H (u,z+e-s • u.val) - r) ≤ s + t * H (u,z) := by
  let S := (univ : Set (U n)) ×ˢ (D : Set (E n)) ×ˢ Metric.closedBall (0 : E n) s
  have hs : IsCompact S := isCompact_univ.prod (D.isCompact.prod (isCompact_closedBall _ _))
  let error (z : U n × E n × E n) :=
    H (z.1,z.2.1 + z.2.2 - s • z.1.val) - r - H (z.1,z.2.1)
  let gap (z : U n × E n × E n) := s - ⟪z.2.2,z.1.val⟫
  have he : Continuous error := by
    have h := hH.cont
    unfold error
    fun_prop
  have hg : Continuous gap := by unfold gap; fun_prop
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ S, error z < 0 ∨ t * error z < gap z := by
    apply hs.eventually_forall_of_forall_eventually
    rintro ⟨u,z,e⟩ hz
    have hnorm : ‖e‖ ≤ s := by
      have hb : e ∈ Metric.closedBall (0 : E n) s := hz.2.2
      rwa [Metric.mem_closedBall, dist_zero_right] at hb
    by_cases hm : e = s • u.val
    · have hn : error (u,z,e) < 0 := by
        simp only [error, hm, add_sub_cancel_right]
        linarith
      filter_upwards [(he.comp continuous_snd).continuousAt.eventually_lt
        continuousAt_const hn] with w hw
      exact Or.inl hw
    · have hn : 0 * error (u,z,e) < gap (u,z,e) := by
        rw [zero_mul]
        exact sub_pos.mpr (strict_offset u hnorm hm)
      filter_upwards [(continuous_fst.mul (he.comp continuous_snd)).continuousAt.eventually_lt
        (hg.comp continuous_snd).continuousAt hn] with w hw
      exact Or.inr hw
  filter_upwards [self_mem_nhdsWithin, ht.filter_mono nhdsWithin_le_nhds] with t ht h
  intro u z hz e he
  have hu : ⟪e,u.val⟫ ≤ s := by
    simpa only [mem_sphere_zero_iff_norm.mp u.property,mul_one] using
      (real_inner_le_norm e u.val).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have hm : (u,z,e) ∈ S := ⟨mem_univ _, hz, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
  have he' : t * error (u,z,e) ≤ gap (u,z,e) := by
    rcases h _ hm with he' | he'
    · exact (mul_nonpos_of_nonneg_of_nonpos ht he'.le).trans (sub_nonneg.mpr hu)
    · exact he'.le
  dsimp [error, gap] at he'
  linarith only [he']

private theorem offset_bound {D : ConvexBody (E n)} (ε : ℝ) (hD : D ≤ K)
    {e : E n} (he : e ∈ σ ε D • unitBall n) : ‖e‖ ≤ σ ε K := by
  change e ∈ (↑(σ ε D • unitBall n) : Set (E n)) at he
  rw [coe_smul, coe_unitBall] at he
  obtain ⟨v, hv, rfl⟩ := he
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  have hd : 0 ≤ σ ε D := mul_nonneg (sq_nonneg _) (width_nonneg D)
  change ‖σ ε D • v‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hd]
  apply (mul_le_of_le_one_right hd hv).trans
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mixedQuermassintegral_mono 0 le_rfl hD) measureReal_nonneg)
    (sq_nonneg ε)

theorem interior_Z_sum (hK : (0 : E n) ∈ interior (K : Set (E n)))
    (hL : (0 : E n) ∈ interior (L : Set (E n))) (ε : ℝ) :
    (0 : E n) ∈ interior (Z ε (K+L) : Set (E n)) := by
  apply interior_mono (s := (K : Set (E n))) _ hK
  intro x hx
  rw [Z, coe_add, coe_add, coe_smul]
  exact ⟨x, ⟨x, hx, 0, interior_subset hL, add_zero x⟩, 0,
    ⟨0, interior_subset (zero_mem_interior_unitBall n), smul_zero _⟩, add_zero x⟩

/-- The enlarged sum of the variations lies in the variation of the
enlarged sum at every sufficiently small nonnegative time. -/
theorem vary_sum_le (hK : (0 : E n) ∈ interior (K : Set (E n)))
    (hL : (0 : E n) ∈ interior (L : Set (E n))) (hF : Test F) (hG : Test G)
    (hH : Test H) (hle : ∀ (u : U n) (x y : E n), H (u,x+y) ≤ F (u,x) + G (u,y))
    (ε : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), Z ε (vary K F t + vary L G t) ≤
      vary (Z ε (K+L)) (trim H (σ ε (K+L)) r) t := by
  let s := σ ε (K+L)
  obtain ⟨_, _, hk⟩ := eventually_vary hK hF
  obtain ⟨_, _, hl⟩ := eventually_vary hL hG
  obtain ⟨_, _, hz⟩ := eventually_vary (interior_Z_sum hK hL ε) (hH.trim s r)
  filter_upwards [self_mem_nhdsWithin, hk, hl, hz, offset_comparison (K+L) hH s hr]
    with t ht htK htL htZ hcomp
  change 0 ≤ t at ht
  have hsub : vary K F t + vary L G t ≤ K + L := by
    change (↑(vary K F t + vary L G t) : Set (E n)) ⊆ (↑(K+L) : Set (E n))
    rw [coe_add, coe_add]
    exact add_subset_add (vary_subset K hF ht) (vary_subset L hG ht)
  change (↑(Z ε (vary K F t + vary L G t)) : Set (E n)) ⊆ _
  rw [htZ.2.1, Z, coe_add]
  rintro _ ⟨z, hz, e, he, rfl⟩ u
  have he' : ‖e‖ ≤ s := offset_bound ε hsub he
  have hc := hcomp u z (hsub hz) e he'
  rw [coe_add] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  have hx' := htK.2.1.subset hx u
  have hy' := htL.2.1.subset hy u
  have hu : ⟪e,u.val⟫ ≤ s := by
    simpa only [mem_sphere_zero_iff_norm.mp u.property,mul_one] using
      (real_inner_le_norm e u.val).trans (mul_le_mul_of_nonneg_right he' (norm_nonneg _))
  have hs : 0 ≤ s := mul_nonneg (sq_nonneg _) (width_nonneg _)
  rw [Z, innerSupportFun_add, innerSupportFun_add, innerSupportFun_smul hs,
    innerSupportFun_unitBall, mem_sphere_zero_iff_norm.mp u.property, mul_one,
    inner_add_left, inner_add_left]
  change _ + t * trim H s r (u,x+y+e) ≤ _ + s
  unfold trim
  dsimp only
  rcases le_total 0 (H (u,x+y+e-s • u.val) - r) with h | h
  · rw [max_eq_left h]
    linarith only [hx', hy', hc, mul_le_mul_of_nonneg_left (hle u x y) ht]
  · rw [max_eq_right h]
    linarith only [hx', hy', hu, mul_nonneg ht (hF.nonneg (u,x)), mul_nonneg ht (hG.nonneg (u,y))]

/-- After cross multiplication, minimality applies even if the
competitor has a nonpositive denominator. -/
theorem compare_vary_sum {w ε : ℝ} {K₀ L₀ : ConvexBody (E n)}
    (hn : 0 < n) (hw : 1/2 < w) (hw' : w < 1)
    (hmin : Minimizer w ε K₀ L₀ K L)
    (hK : (0 : E n) ∈ interior (K : Set (E n)))
    (hL : (0 : E n) ∈ interior (L : Set (E n))) (hF : Test F) (hG : Test G)
    (hH : Test H) (hle : ∀ (u : U n) (x y : E n), H (u,x+y) ≤ F (u,x) + G (u,y))
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ m : ℝ, 0 < m →
      (∀ z : E n, volume.real ((vary K F t : Set (E n)) ∩ (z +ᵥ (vary L G t : Set (E n)))) ≤ m^n) →
      v (Z ε (K+L)) * T w ε K₀ L₀ (vary K F t) (vary L G t) m ≤
        v (vary (Z ε (K+L)) (trim H (σ ε (K+L)) r) t) * T w ε K₀ L₀ K L 1 := by
  obtain ⟨_, _, hk⟩ := eventually_vary hK hF
  obtain ⟨_, _, hl⟩ := eventually_vary hL hG
  filter_upwards [hk, hl, vary_sum_le hK hL hF hG hH hle ε hr] with t htK htL ht
  intro m hm hmax
  exact (hmin.compare_radius hn hw hw' ⟨0, htK.2.2.2⟩ ⟨0, htL.2.2.2⟩ hm hmax).trans
    (mul_le_mul_of_nonneg_right (v_mono ht) hmin.positive.le)

/-- Restore the unaltered speed by letting the decrease tend to zero. -/
theorem integral_trim [NeZero n] (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty)
    (hH : Test H) (s : ℝ) :
    Tendsto (fun r => ∫ z, trim H s r z ∂joint K) (𝓝[≥] (0 : ℝ))
      (𝓝 (∫ z, H (z.1,z.2 - s • z.1.val) ∂joint K)) := by
  have : IsFiniteMeasure (joint K) := joint_finite hn hK
  let f (z : U n × E n) := H (z.1,z.2 - s • z.1.val)
  have hf : Continuous f := by
    have hh := hH.cont
    unfold f
    fun_prop
  obtain ⟨M, hM⟩ := (isCompact_univ.prod K.isCompact).exists_bound_of_continuousOn hf.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall fun r => (hH.trim s r).cont.aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    apply (ae_map_iff (ae_pair hn hK)
      (isClosed_le (hH.trim s r).cont.norm continuous_const).measurableSet).mpr
    filter_upwards [ae_frontier K] with x hx
    let z := (normal K x, x)
    have h : ‖f z‖ ≤ M := hM z ⟨mem_univ _, K.isClosed.frontier_subset hx⟩
    change ‖max (f z - r) 0‖ ≤ M
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    rw [Real.norm_of_nonneg (show 0 ≤ f z from hH.nonneg _)] at h
    exact max_le ((sub_le_self _ hr).trans h) ((hH.nonneg _).trans h)
  · refine Eventually.of_forall fun z => ?_
    have hc : Continuous (fun r : ℝ => max (f z - r) 0) := by fun_prop
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ici 0))
    simp only [sub_zero, max_eq_left (show 0 ≤ f z from hH.nonneg _)] at ht
    exact ht

end Dar.Boundary
