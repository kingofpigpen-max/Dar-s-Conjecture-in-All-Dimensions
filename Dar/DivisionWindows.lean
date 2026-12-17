module

public import Dar.DivisionMap

@[expose] public section

/-!
# Compression of disjoint windows

Consider two disjoint intervals of heights, with a gap of length g.
The volume in the gap is at least the smaller of the two volumes in
the strips of width g at the outer ends of the combined interval.
Indeed, the gap strip contains a Minkowski interpolation of these end
strips. Thus removing the less costly end instead of the gap gives a
single window of the same total width and at least the original volume.
-/

open Filter MeasureTheory Set
open scoped Pointwise Topology ENNReal

namespace Dar.Division

variable {j : ℕ} {X Y : Set (ℝ × Space j)} {a b c d : ℝ}

private theorem gap_estimate (hy : IsCompact Y) (cy : Convex ℝ Y)
    (hab : a ≤ b) (hcd : c ≤ d) :
    min (volume.real (W Y a (a + (c-b)))) (volume.real (W Y (d - (c-b)) d)) ≤
      volume.real (W Y b c) := by
  have hind : b ∈ Icc a (d - (c-b)) := ⟨hab, by linarith⟩
  have hseg : b ∈ segment ℝ a (d - (c-b)) := by
    rw [segment_eq_Icc (le_trans hind.1 hind.2)]
    exact hind
  obtain ⟨u,v,hu,hv,huv,he⟩ := hseg
  simp only [smul_eq_mul] at he
  refine (min_volume_le (compact_W hy _ _) (compact_W hy _ _) hu hv huv).trans
    (measureReal_mono ?_ (compact_W hy b c).measure_lt_top.ne)
  rintro _ ⟨_, ⟨x,hx,rfl⟩, _, ⟨y,hy',rfl⟩, rfl⟩
  have h₁ : a ≤ x.1 := hx.2.1
  have h₂ : x.1 ≤ a + (c-b) := hx.2.2
  have h₃ : d - (c-b) ≤ y.1 := hy'.2.1
  have h₄ : y.1 ≤ d := hy'.2.2
  refine ⟨cy hx.1 hy'.1 hu hv huv, ?_⟩
  change u * x.1 + v * y.1 ∈ Icc b c
  constructor
  · exact he.ge.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ hu)
      (mul_le_mul_of_nonneg_left h₃ hv))
  · refine (add_le_add (mul_le_mul_of_nonneg_left h₂ hu)
      (mul_le_mul_of_nonneg_left h₄ hv)).trans ?_
    linarith only [he, congrArg (fun t => t * (c-b)) huv]

/-- Replace two ordered disjoint windows by one inside their hull. -/
theorem compress_two (hy : IsCompact Y) (cy : Convex ℝ Y)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ∃ p q : ℝ, a ≤ p ∧ p ≤ q ∧ q ≤ d ∧ q - p = (b-a)+(d-c) ∧
      volume.real (W Y a b) + volume.real (W Y c d) ≤ volume.real (W Y p q) := by
  have h := gap_estimate hy cy hab hcd
  have h₁ := add_W hy hab hbc
  have h₂ := add_W hy (hab.trans hbc) hcd
  rcases min_le_iff.mp h with hl | hr
  · have ha : a ≤ a+(c-b) := by linarith
    have hb : a+(c-b) ≤ d := by linarith
    exact ⟨a+(c-b), d, ha, hb, le_rfl, by ring, by linarith only [hl,h₁,h₂,add_W hy ha hb]⟩
  · have ha : a ≤ d-(c-b) := by linarith
    have hb : d-(c-b) ≤ d := by linarith
    exact ⟨a, d-(c-b), le_rfl, ha, hb, by ring, by linarith only [hr,h₁,h₂,add_W hy ha hb]⟩

/-- Three windows are enough to isolate any one interior strip. -/
theorem compress_three (hy : IsCompact Y) (cy : Convex ℝ Y)
    {e f D : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f)
    (hw : (b-a)+(d-c)+(f-e) ≤ D) (hb : ∀ t, volume.real (W Y t (t+D)) ≤ 1) :
    volume.real (W Y a b) + volume.real (W Y c d) + volume.real (W Y e f) ≤ 1 := by
  obtain ⟨p,q,_,hpq,hq,h₁,h₂⟩ := compress_two hy cy hab hbc hcd
  obtain ⟨s,t,_,_,_,h₃,h₄⟩ := compress_two hy cy hpq (hq.trans hde) hef
  have ht : t ≤ s+D := by linarith only [h₁,h₃,hw]
  have hs : W Y s t ⊆ W Y s (s+D) := fun _ h => ⟨h.1, h.2.1, h.2.2.trans ht⟩
  exact ((add_le_add h₂ le_rfl).trans h₄).trans
    ((measureReal_mono hs (compact_W hy _ _).measure_lt_top.ne).trans (hb s))

/-- Pull a translated overlap back to the unshifted second summand.
The resulting window has width at most that of the first strip. -/
theorem overlap_window (hy : IsCompact Y) {m : ℝ}
    (hm : 0 < m) (he : m ∈ range fun z => volume.real (W X a b ∩ shift z (W Y c d))) :
    ∃ p q : ℝ, c ≤ p ∧ p ≤ q ∧ q ≤ d ∧ q-p ≤ b-a ∧ m ≤ volume.real (W Y p q) := by
  obtain ⟨z, hz⟩ := he
  change volume.real (W X a b ∩ shift z (W Y c d)) = m at hz
  let p := max c (a-z.1)
  let q := min d (b-z.1)
  have hs : W X a b ∩ shift z (W Y c d) ⊆ shift z (W Y p q) := by
    rintro _ ⟨hx, y, hy', rfl⟩
    have h : z.1 + y.1 ∈ Icc a b := hx.2
    exact ⟨y, ⟨hy'.1, max_le hy'.2.1 (by linarith [h.1]),
      le_min hy'.2.2 (by linarith [h.2])⟩, rfl⟩
  obtain ⟨x,hx⟩ := nonempty_of_measureReal_ne_zero (hz.trans_gt hm).ne'
  obtain ⟨y,hy',_⟩ := hs hx
  have hpq : p ≤ q := le_trans hy'.2.1 hy'.2.2
  have hw : q-p ≤ b-a := by
    have h₁ : a-z.1 ≤ p := le_max_right _ _
    have h₂ : q ≤ b-z.1 := min_le_right _ _
    linarith
  have ht : IsCompact (shift z (W Y p q)) :=
    (compact_W hy p q).image (continuous_const.add continuous_id)
  refine ⟨p, q, le_max_left _ _, hpq, min_le_left _ _, hw, ?_⟩
  refine hz.ge.trans ((measureReal_mono hs ht.measure_lt_top.ne).trans_eq ?_)
  let : (volume : Measure (ℝ × Space j)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [Measure.real, shift, image_add_left, measure_preimage_add]
  rfl

/-- Independent maximizing translations on the three pieces cannot
produce a larger total overlap than the original window. -/
theorem overlap_sum_le (hy : IsCompact Y) (cy : Convex ℝ Y)
    {l r s t m₁ m₂ m₃ : ℝ}
    (hb : ∀ u, volume.real (W Y u (u+(r-l))) ≤ 1)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (e₁ : m₁ ∈ range fun z => volume.real (W X l a ∩ shift z (W Y s c)))
    (e₂ : m₂ ∈ range fun z => volume.real (W X a b ∩ shift z (W Y c d)))
    (e₃ : m₃ ∈ range fun z => volume.real (W X b r ∩ shift z (W Y d t))) :
    m₁ + m₂ + m₃ ≤ 1 := by
  obtain ⟨p,q,_,hpq,hq,w₁,hp⟩ := overlap_window hy h₁ e₁
  obtain ⟨u,v,hu,huv,hv,w₂,hm⟩ := overlap_window hy h₂ e₂
  obtain ⟨x,y,hx,hxy,_,w₃,hn⟩ := overlap_window hy h₃ e₃
  refine (add_le_add (add_le_add hp hm) hn).trans
    (compress_three hy cy hpq (hq.trans hu) huv (hv.trans hx) hxy ?_ hb)
  linarith only [w₁,w₂,w₃]

end Dar.Division
