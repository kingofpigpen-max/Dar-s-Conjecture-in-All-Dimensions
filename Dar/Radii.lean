module

public import Dar.Bodies

@[expose] public section

/-!
# Relative inradius and circumradius

For compact bodies with interior in positive dimension both extremal
dilates exist. To get compact parameters for the smaller dilate, fix a
point u of L and record its image in K together with the scale. The
reverse inclusion follows by interchanging the bodies and inverting
the scale. Convexity enters only in the last step, where a containing
translate at unit scale gives the exact maximum overlap.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace Dar.Bodies

variable {n : ℕ} (P : Bodies n)

/-- A translate of rL is contained in K. -/
def Inscribed (r : ℝ) : Prop :=
  0 < r ∧ ∃ x, shift x (r • P.L) ⊆ P.K

/-- Some translate of RL contains K. -/
def Circumscribed (R : ℝ) : Prop :=
  0 < R ∧ ∃ y, P.K ⊆ shift y (R • P.L)

variable {K L : Set (Space n)}

private theorem small_dilate (ik : (interior K).Nonempty) (l : IsCompact L) :
    ∃ r : ℝ, 0 < r ∧ ∃ z, shift z (r • L) ⊆ K := by
  obtain ⟨x, hx⟩ := ik
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨C, hC, hbound⟩ := l.isBounded.exists_pos_norm_le
  let r := ε / (2 * C)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, hr, x, ?_⟩
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  apply hball
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr]
  calc
    r * ‖y‖ ≤ r * C := mul_le_mul_of_nonneg_left (hbound y hy) hr.le
    _ = ε / 2 := by unfold r; field_simp
    _ < ε := half_lt_self hε

private theorem nontrivial_of_interior (hn : 0 < n) (il : (interior L).Nonempty) :
    L.Nontrivial := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, hx⟩ := il
  rcases eq_singleton_or_nontrivial (interior_subset hx) with h | h
  · rw [h, interior_singleton] at hx
    contradiction
  · exact h

/-- If the images of u and v both lie in K, their distance bounds the scale. -/
private theorem greatest_scale (hn : 0 < n) (k : IsCompact K) (l : IsCompact L)
    (ik : (interior K).Nonempty) (il : (interior L).Nonempty) :
    ∃ r, IsGreatest {r : ℝ | 0 < r ∧ ∃ z, shift z (r • L) ⊆ K} r := by
  obtain ⟨v, hv, u, hu, hne⟩ := nontrivial_of_interior hn il
  obtain ⟨C, hC⟩ := k.isBounded.exists_norm_le
  let B := (C + C) / ‖v - u‖
  let F := ⋂ y ∈ L, (fun p : ℝ × Space n => p.2 + p.1 • (y - u)) ⁻¹' K
  let S := (Icc 0 B ×ˢ K) ∩ F
  have hc : IsCompact S :=
    (isCompact_Icc.prod k).inter_right (isClosed_biInter fun y _ =>
      k.isClosed.preimage (continuous_snd.add (continuous_fst.smul continuous_const)))
  have mem {t : ℝ} {z : Space n} (ht : 0 < t) (h : shift z (t • L) ⊆ K) :
      (t, z + t • u) ∈ S := by
    have himg (y : Space n) (hy : y ∈ L) : z + t • y ∈ K :=
      h ⟨_, smul_mem_smul_set hy, rfl⟩
    refine ⟨⟨⟨ht.le, ?_⟩, himg u hu⟩, mem_iInter₂.mpr ?_⟩
    · apply (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr
      have hdiff := (norm_sub_le (z + t • v) (z + t • u)).trans
        (add_le_add (hC _ (himg v hv)) (hC _ (himg u hu)))
      rwa [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hdiff
    · intro y hy
      change z + t • u + t • (y - u) ∈ K
      rw [smul_sub, add_assoc, add_sub_cancel]
      exact himg y hy
  obtain ⟨t, ht, z, hz⟩ := small_dilate ik l
  obtain ⟨p, hp, hmax⟩ := hc.exists_isMaxOn ⟨_, mem ht hz⟩ continuous_fst.continuousOn
  refine ⟨p.1, ⟨ht.trans_le (hmax (mem ht hz)), p.2 - p.1 • u, ?_⟩, ?_⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    change p.2 - p.1 • u + p.1 • y ∈ K
    rw [sub_add_eq_add_sub, add_sub_assoc, ← smul_sub]
    exact mem_iInter₂.mp hp.2 y hy
  · rintro t ⟨ht, z, hz⟩
    exact hmax (mem ht hz)

/-- The relative inradius is attained. -/
theorem exists_isGreatest_inscribed (hn : 0 < n) :
    ∃ r, IsGreatest {r : ℝ | P.Inscribed r} r :=
  greatest_scale hn P.compactK P.compactL P.intK P.intL

private theorem contains_iff_inverse {R : ℝ} (hR : 0 < R) :
    (∃ z, K ⊆ shift z (R • L)) ↔ ∃ w, shift w (R⁻¹ • K) ⊆ L := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨-(R⁻¹ • z), ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hz hx
    change -(R⁻¹ • z) + R⁻¹ • (z + R • y) ∈ L
    rw [smul_add, inv_smul_smul₀ hR.ne', neg_add_cancel_left]
    exact hy
  · rintro ⟨w, hw⟩
    refine ⟨-(R • w), fun x hx => ?_⟩
    have h : w + R⁻¹ • x ∈ L := hw ⟨_, smul_mem_smul_set hx, rfl⟩
    refine ⟨_, smul_mem_smul_set h, ?_⟩
    change -(R • w) + R • (w + R⁻¹ • x) = x
    rw [smul_add, smul_inv_smul₀ hR.ne', neg_add_cancel_left]

/-- The relative circumradius is the reciprocal inradius for the reversed pair. -/
theorem exists_isLeast_circumscribed (hn : 0 < n) :
    ∃ R, IsLeast {R : ℝ | P.Circumscribed R} R := by
  obtain ⟨r, ⟨hr, h⟩, hmax⟩ := greatest_scale hn P.compactL P.compactK P.intL P.intK
  refine ⟨r⁻¹, ⟨inv_pos.mpr hr, (contains_iff_inverse (inv_pos.mpr hr)).mpr ?_⟩, ?_⟩
  · rwa [inv_inv]
  · rintro R ⟨hR, hsub⟩
    have hle : R⁻¹ ≤ r := hmax ⟨inv_pos.mpr hR, (contains_iff_inverse hR).mp hsub⟩
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hR) hle

/-- Convexity makes the dilates nested after a suitable translation. -/
private theorem nested_dilates {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ∃ d, shift d (s • P.L) ⊆ t • P.L := by
  obtain ⟨u, hu⟩ := P.intL
  have ht := hs.trans_le hst
  have hα : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one ht).mpr hst)
  refine ⟨t • ((1 - s / t) • u), ?_⟩
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  have h := P.convexL (interior_subset hu) hv hα (div_pos hs ht).le (sub_add_cancel 1 (s / t))
  refine ⟨_, h, ?_⟩
  change t • ((1 - s / t) • u + (s / t) • v) = t • ((1 - s / t) • u) + s • v
  rw [smul_add, ← mul_smul t (s / t), mul_div_cancel₀ _ ht.ne']

/-- If a translate of rL fits inside K with r ≥ 1, then all of L can overlap K. -/
theorem max_eq_min_of_inscribed {r : ℝ} (h : P.Inscribed r) (hr : 1 ≤ r) :
    P.M = min (volume.real P.K) (volume.real P.L) := by
  obtain ⟨_, x, hx⟩ := h
  obtain ⟨d, hd⟩ := P.nested_dilates zero_lt_one hr
  rw [one_smul] at hd
  have hsub : shift (x + d) P.L ⊆ P.K := by
    rintro _ ⟨y, hy, rfl⟩
    change x + d + y ∈ P.K
    rw [add_assoc]
    exact hx ⟨_, hd ⟨y, hy, rfl⟩, rfl⟩
  have hm : volume.real (P.K ∩ shift (x + d) P.L) ≤ P.M := P.maximum.2 (mem_range_self _)
  rw [inter_eq_right.mpr hsub, Measure.real, shift, image_add_left, measure_preimage_add] at hm
  exact le_antisymm (le_min P.max_le.1 P.max_le.2) ((min_le_right _ _).trans hm)

/-- If a translate of RL contains K with R ≤ 1, then all of K can overlap L. -/
theorem max_eq_min_of_circumscribed {R : ℝ} (h : P.Circumscribed R) (hR : R ≤ 1) :
    P.M = min (volume.real P.K) (volume.real P.L) := by
  obtain ⟨hR₀, x, hx⟩ := h
  obtain ⟨d, hd⟩ := P.nested_dilates hR₀ hR
  rw [one_smul] at hd
  have hsub : P.K ⊆ shift (x - d) P.L := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := hx hy
    refine ⟨d + v, hd ⟨v, hv, rfl⟩, ?_⟩
    change x - d + (d + v) = x + v
    rw [← add_assoc, sub_add_cancel]
  have hm : volume.real (P.K ∩ shift (x - d) P.L) ≤ P.M := P.maximum.2 (mem_range_self _)
  rw [inter_eq_left.mpr hsub] at hm
  exact le_antisymm (le_min P.max_le.1 P.max_le.2) ((min_le_left _ _).trans hm)

end Dar.Bodies
