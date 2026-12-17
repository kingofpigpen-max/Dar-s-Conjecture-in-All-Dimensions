module

public import Dar.DivisionVolume

@[expose] public section

/-!
# Simultaneous thin strips of a common volume fraction

A median height of a compact convex body of positive volume belongs
to the projection of the interior. The cumulative volume increases
strictly to its right. Two bodies can therefore be divided at their
medians and at arbitrarily close heights with the same two volume
fractions for both bodies.
-/

open MeasureTheory Set Filter
open scoped Pointwise Topology

namespace Dar.Division

variable {j : ℕ} {X Y : Set (ℝ × Space j)} {a b c d : ℝ}

private theorem median (hx : IsCompact X) (cx : Convex ℝ X) (ix : (interior X).Nonempty) :
    ∃ a : ℝ, (∃ x, (a,x) ∈ interior X) ∧ F X a = (1/2) * volume.real X := by
  obtain ⟨l,r,hlr,hs⟩ := height_bounds hx ix
  obtain ⟨hl,hr⟩ := F_endpoints hx hlr.le hs
  have hp := positive_volume hx ix
  obtain ⟨a, ha, he⟩ := intermediate_value_Ioo hlr.le (continuous_F hx).continuousOn
    (show (1/2) * volume.real X ∈ Ioo (F X l) (F X r) by rw [hl, hr]; constructor <;> linarith)
  have hleft : 0 < volume.real (W X l a) := by rw [volume_W hx ha.1.le, he, hl]; linarith
  have hright : 0 < volume.real (W X a r) := by rw [volume_W hx ha.2.le, he, hr]; linarith
  obtain ⟨x, hx'⟩ := positive_interior (convex_W cx l a) hleft
  obtain ⟨y, hy'⟩ := positive_interior (convex_W cx a r) hright
  have hint : a ∈ Prod.fst '' interior X := by
    have hc := (cx.interior.linear_image (LinearMap.fst ℝ ℝ (Space j))).ordConnected
    exact hc.out (mem_image_of_mem _ (interior_mono inter_subset_left hx'))
      (mem_image_of_mem _ (interior_mono inter_subset_left hy'))
      ⟨(interior_subset hx').2.2, (interior_subset hy').2.1⟩
  obtain ⟨⟨_, x'⟩, hx'', rfl⟩ := hint
  exact ⟨_, ⟨x', hx''⟩, he⟩

private theorem strictly_more (hx : IsCompact X) (ha : ∃ x, (a,x) ∈ interior X)
    (hab : a < b) : F X a < F X b := by
  obtain ⟨x, hx'⟩ := ha
  have hi : ∀ᶠ s in 𝓝[>] a, (s,x) ∈ interior X :=
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (isOpen_interior.mem_nhds hx')
  obtain ⟨s, hs, hs'⟩ := (hi.and (show ∀ᶠ s in 𝓝[>] a, s ∈ Ioo a b
    from Ioo_mem_nhdsGT hab)).exists
  have hsub : interior X ∩ Prod.fst ⁻¹' Ioo a b ⊆ interior (W X a b) :=
    interior_maximal (inter_subset_inter interior_subset (preimage_mono Ioo_subset_Icc_self))
      (isOpen_interior.inter (isOpen_Ioo.preimage continuous_fst))
  have hp := positive_volume (compact_W hx a b) ⟨(s,x), hsub ⟨hs,hs'⟩⟩
  rwa [volume_W hx hab.le, sub_pos] at hp

private theorem next_fraction (hx : IsCompact X) (ix : (interior X).Nonempty)
    (ha : ∃ x, (a,x) ∈ interior X) (he : F X a = (1/2) * volume.real X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℝ, 0 < q ∧ ∀ t ∈ Ioo 0 q,
      ∃ b ∈ Ioo a (a + ε), F X b = (1/2+t) * volume.real X := by
  have hp := positive_volume hx ix
  have h := strictly_more hx ha (lt_add_of_pos_right a hε)
  refine ⟨(F X (a+ε) - F X a) / volume.real X, div_pos (sub_pos.mpr h) hp, ?_⟩
  intro t ht
  apply intermediate_value_Ioo (le_add_of_nonneg_right hε.le) (continuous_F hx).continuousOn
  have h₁ := mul_pos ht.1 hp
  have h₂ := (lt_div_iff₀ hp).mp ht.2
  constructor <;> linarith

/-- Simultaneous volume quantiles for two convex bodies. -/
theorem fractions (hx : IsCompact X) (hy : IsCompact Y)
    (cx : Convex ℝ X) (cy : Convex ℝ Y) (ix : (interior X).Nonempty)
    (iy : (interior Y).Nonempty) :
    ∃ a c : ℝ, (∃ x, (a,x) ∈ interior X) ∧ (∃ y, (c,y) ∈ interior Y) ∧
      F X a = (1/2)*volume.real X ∧ F Y c = (1/2)*volume.real Y ∧
      ∀ ε : ℝ, 0 < ε → ∃ b d t : ℝ, a < b ∧ b < a+ε ∧ c < d ∧ d < c+ε ∧
        0 < t ∧ t < 1/2 ∧ F X b = (1/2+t)*volume.real X ∧ F Y d = (1/2+t)*volume.real Y := by
  obtain ⟨a, ha, ha'⟩ := median hx cx ix
  obtain ⟨c, hc, hc'⟩ := median hy cy iy
  refine ⟨a, c, ha, hc, ha', hc', ?_⟩
  intro ε hε
  obtain ⟨p, hp, hX⟩ := next_fraction hx ix ha ha' hε
  obtain ⟨q, hq, hY⟩ := next_fraction hy iy hc hc' hε
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min (show (0 : ℝ) < 1/2 by norm_num) (lt_min hp hq))
  obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp ht'
  obtain ⟨b, hb, hb'⟩ := hX t ⟨ht, (lt_min_iff.mp ht₂).1⟩
  obtain ⟨d, hd, hd'⟩ := hY t ⟨ht, (lt_min_iff.mp ht₂).2⟩
  exact ⟨b, d, t, hb.1, hb.2, hd.1, hd.2, ht, ht₁, hb', hd'⟩

private theorem sum_volume_le (hx : IsCompact X) (hy : IsCompact Y) (a b c d : ℝ) :
    volume.real (W X a b + W Y c d) ≤ volume.real (W (X+Y) (a+c) (b+d)) := by
  apply measureReal_mono _ (compact_W (hx.add hy) _ _).measure_lt_top.ne
  rintro _ ⟨x,hx',y,hy',rfl⟩
  exact ⟨add_mem_add hx'.1 hy'.1,
    add_le_add hx'.2.1 hy'.2.1, add_le_add hx'.2.2 hy'.2.2⟩

/-- The three Minkowski sums occupy consecutive strips in X+Y.
Common boundary levels have zero volume. -/
theorem sum_volumes_le (hx : IsCompact X) (hy : IsCompact Y) {l a b r s c d t : ℝ}
    (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ r) (hc : s ≤ c) (hcd : c ≤ d) (hd : d ≤ t) :
    volume.real (W X l a + W Y s c) + volume.real (W X a b + W Y c d) +
      volume.real (W X b r + W Y d t) ≤ volume.real (X+Y) := by
  refine (add_le_add (add_le_add (sum_volume_le hx hy l a s c) (sum_volume_le hx hy a b c d))
    (sum_volume_le hx hy b r d t)).trans ?_
  rw [add_W (hx.add hy) (add_le_add ha hc) (add_le_add hab hcd),
    add_W (hx.add hy) (add_le_add (ha.trans hab) (hc.trans hcd)) (add_le_add hb hd)]
  exact measureReal_mono inter_subset_left (hx.add hy).measure_lt_top.ne

end Dar.Division
