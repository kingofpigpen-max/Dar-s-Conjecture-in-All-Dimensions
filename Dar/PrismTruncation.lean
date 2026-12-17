module

public import Dar.PrismEnvelope
import PaperLib.Geometry.Convex.Homothetic

@[expose] public section

/-!
# Removal of a cap lying in the interior of the contact envelope

When a fixed cap remains in the envelope under small translations,
removing it subtracts a constant from the overlap near the origin.
The origin thus remains a local maximum. By Brunn–Minkowski this
maximum is global, even if the envelope itself is unbounded.
-/

open MeasureTheory Set Convex Filter
open scoped Pointwise RealInnerProductSpace Topology

namespace Dar.Prism
open Competitor Division

variable {n j : ℕ} {K L C : ConvexBody (E n)} {μ ν : Measure (U n)} {u : U n}

variable {A B R : Set (E n)}

/-- A local maximum at zero is global when the two sets are convex,
the first closed and the second compact. -/
theorem overlap_le_of_local_max (hn : 0 < n) (ha : IsClosed A) (ca : Convex ℝ A)
    (hb : IsCompact B) (cb : Convex ℝ B) (hne : (A ∩ B).Nonempty)
    (hmax : ∀ᶠ z in 𝓝 (0 : E n), volume.real (A ∩ (z +ᵥ B)) ≤ volume.real (A ∩ B))
    (z : E n) : volume.real (A ∩ (z +ᵥ B)) ≤ volume.real (A ∩ B) := by
  by_contra! h
  have hz := nonempty_of_measureReal_ne_zero ((measureReal_nonneg.trans_lt h).ne')
  have htend : Tendsto (fun t : ℝ => t • z) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, zero_smul] using
      ((tendsto_id (x := 𝓝 (0 : ℝ))).smul_const z).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t, h₁, ht⟩ := ((htend.eventually hmax).and
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one)).exists
  have hsub : (1 - t) • (A ∩ B) + t • (A ∩ (z +ᵥ B)) ⊆ A ∩ ((t • z) +ᵥ B) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have hca := ca hx.1 hy.1 (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    refine ⟨hca, ?_⟩
    obtain ⟨v,hv,rfl⟩ := hy.2
    refine ⟨(1 - t) • x + t • v, cb hx.2 hv (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t), ?_⟩
    change t • z + ((1 - t) • x + t • v) = (1 - t) • x + t • (z + v)
    rw [smul_add, add_left_comm]
  have hdim : Module.finrank ℝ (E n) ≠ 0 := by rw [finrank_euclideanSpace_fin]; exact hn.ne'
  have hfin := ((hb.vadd (t • z)).inter_left ha).measure_lt_top (μ := volume)
  have hbm := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le hdim hne hz
    ((hb.vadd z).inter_left ha).measurableSet.nullMeasurableSet
    (sub_nonneg.mpr ht.2.le) ht.1.le ((measure_mono hsub).trans_lt hfin).ne
  rw [finrank_euclideanSpace_fin] at hbm
  have hroot := hbm.trans (Real.rpow_le_rpow measureReal_nonneg
    ((measureReal_mono hsub hfin.ne).trans h₁) (by positivity))
  have hstrict := Real.rpow_lt_rpow measureReal_nonneg h (show 0 < (n : ℝ)⁻¹ by positivity)
  linarith only [hroot, mul_lt_mul_of_pos_left hstrict ht.1]

-- Removing Rᶜ from B subtracts precisely the discarded volume, provided
-- the discarded region after translation lies in A.
private theorem overlap_difference (ha : IsClosed A) (hb : IsCompact B) (hr : IsCompact R)
    (hs : R ⊆ B) {z : E n} (hz : z +ᵥ (B \ R) ⊆ A) :
    volume.real (A ∩ (z +ᵥ R)) = volume.real (A ∩ (z +ᵥ B)) -
      (volume.real B - volume.real R) := by
  have he : (A ∩ (z +ᵥ B)) \ (A ∩ (z +ᵥ R)) = z +ᵥ (B \ R) := by
    rw [vadd_set_sdiff] at hz ⊢
    ext x
    exact ⟨fun h => ⟨h.1.2, fun hn => h.2 ⟨h.1.1, hn⟩⟩,
      fun h => ⟨⟨hz h, h.1⟩, fun hn => h.2 hn.2⟩⟩
  have hsub : A ∩ (z +ᵥ R) ⊆ A ∩ (z +ᵥ B) := inter_subset_inter Subset.rfl (image_mono hs)
  have hv := congrArg (Measure.real volume) he
  have htrans : volume.real (z +ᵥ (B \ R)) = volume.real (B \ R) := by
    rw [Measure.real, measure_vadd]
    rfl
  rw [measureReal_sdiff hsub ((hr.vadd z).inter_left ha).measurableSet
    ((hb.vadd z).inter_left ha).measure_lt_top.ne, htrans,
    measureReal_sdiff hs hr.measurableSet hb.measure_lt_top.ne] at hv
  linarith only [hv]

/-- If the discarded region has compact closure in the interior of A,
truncation preserves maximum position. -/
theorem truncated_overlap (hn : 0 < n) (ha : IsClosed A) (ca : Convex ℝ A)
    (hb : IsCompact B) (hr : IsCompact R) (cr : Convex ℝ R) (hs : R ⊆ B)
    (hi : 0 ∈ interior (A ∩ R))
    (hunit : volume.real (A ∩ B) = 1)
    (hmax : ∀ z : E n, volume.real (A ∩ (z +ᵥ B)) ≤ 1)
    {T : Set (E n)} (ht : IsCompact T) (hd : B \ R ⊆ T) (hint : T ⊆ interior A) :
    volume.real B - volume.real R < 1 ∧
      ∀ z : E n, volume.real (A ∩ (z +ᵥ R)) ≤ 1 - (volume.real B - volume.real R) := by
  let S : Set (E n × E n) := {p | p.1 + p.2 ∈ interior A}
  have hopen : IsOpen S := isOpen_interior.preimage (continuous_fst.add continuous_snd)
  have hsub : ({0} : Set (E n)) ×ˢ T ⊆ S := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    obtain rfl : z = 0 := hz
    exact show 0 + x ∈ interior A by rw [zero_add]; exact hint hx
  obtain ⟨U,V,hU,_,hu,hv,huv⟩ := generalized_tube_lemma isCompact_singleton ht hopen hsub
  have he (z : E n) (hz : z ∈ U) : volume.real (A ∩ (z +ᵥ R)) =
      volume.real (A ∩ (z +ᵥ B)) - (volume.real B - volume.real R) := by
    apply overlap_difference ha hb hr hs
    rintro x ⟨y,hy,rfl⟩
    exact interior_subset (huv (show (z,y) ∈ U ×ˢ V from ⟨hz,hv (hd hy)⟩))
  have hu' := hu (mem_singleton _)
  have hzero := he 0 hu'
  rw [zero_vadd, zero_vadd, hunit] at hzero
  have hp : 0 < volume.real (A ∩ R) :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume ⟨0,hi⟩).ne'
      (hr.inter_left ha).measure_lt_top.ne
  refine ⟨by linarith only [hzero,hp], ?_⟩
  rw [← hzero]
  apply overlap_le_of_local_max hn ha ca hr cr ⟨0,interior_subset hi⟩
  filter_upwards [hU.mem_nhds hu'] with z hz
  rw [he z hz, hzero]
  exact sub_le_sub (hmax z) le_rfl

/-- The lower part of L after a cut in direction u. -/
def low (L : ConvexBody (E n)) (u : U n) (c : ℝ) : Set (E n) :=
  (L : Set (E n)) ∩ {x | ⟪x,u.1⟫ ≤ c}

/-- A missing contact gives a deletion of positive volume less than one.
All translates of the remaining part obey the sharpened overlap bound. -/
theorem deletion (hn : 0 < n) (hc : Contacts K L C μ ν)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ (L : Set (E n)))
    (hfail : ¬FaceContact C K μ u) :
    ∃ c t : ℝ, 0 < t ∧ t < 1 ∧
      volume.real (low L u c) = volume.real (L : Set (E n)) - t ∧
      ∀ z : E n, volume.real ((K : Set (E n)) ∩ (z +ᵥ low L u c)) ≤ 1 - t := by
  obtain ⟨c, hc₀, hc₁, hint⟩ := cap_interior hn hc hi hfail
  let A := envelope K μ
  let R := low L u c
  have he : A ∩ (L : Set (E n)) = (C : Set (E n)) := envelope_inter hn hc hi
  have hr : IsCompact R := L.isCompact.inter_right
    (isClosed_le (continuous_id.inner continuous_const) continuous_const)
  have cr : Convex ℝ R := by
    apply L.convex.inter
    intro x hx y hy a b ha hb hab
    change ⟪a • x + b • y,u.1⟫ ≤ c
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  have hiR : 0 ∈ interior (A ∩ R) := by
    unfold R low
    rw [← inter_assoc, he, interior_inter]
    refine ⟨hc.inside, interior_maximal ?_ (isOpen_lt (continuous_id.inner
      (continuous_const (y := u.1))) (continuous_const (y := c))) ?_⟩
    · exact fun _ hx => le_of_lt hx
    · change ⟪(0 : E n),u.1⟫ < c
      rwa [inner_zero_left]
  have hdiff : (L : Set (E n)) \ R ⊆ (L : Set (E n)) ∩ {x | c ≤ ⟪x,u.1⟫} :=
    fun x hx => ⟨hx.1, show c ≤ ⟪x,u.1⟫ from (not_le.mp (fun h => hx.2 ⟨hx.1,h⟩)).le⟩
  obtain ⟨ht,hb⟩ := truncated_overlap hn (closed_envelope K μ) (convex_envelope K μ)
    L.isCompact hr cr inter_subset_left hiR (he.symm ▸ hc.unit) (envelope_overlap_le hn hc)
    (L.isCompact.inter_right (isClosed_le continuous_const (continuous_id.inner continuous_const)))
    hdiff hint
  have hpos : volume.real R < volume.real (L : Set (E n)) := by
    by_contra! h
    have heq := PaperLib.Convex.eq_of_subset_of_volume_real_le hr.isClosed L.convex
      ⟨0,interior_mono inter_subset_right hiR⟩ inter_subset_left L.isCompact.isBounded h
    obtain ⟨x,hx,hx'⟩ := C.exists_mem_inner_eq_innerSupportFun u.1
    have hy : x ∈ R := heq.symm.subset (hi.subset hx).2
    exact hc₁.not_ge (hx'.symm.trans_le hy.2)
  refine ⟨c, _, sub_pos.mpr hpos, ht, (sub_sub_cancel _ _).symm, fun z => ?_⟩
  exact (measureReal_mono (inter_subset_inter (subset_envelope K μ) Subset.rfl)
    ((hr.vadd z).inter_left (closed_envelope K μ)).measure_lt_top.ne).trans (hb z)

end Dar.Prism
