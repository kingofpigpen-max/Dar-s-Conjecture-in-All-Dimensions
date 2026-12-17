module

public import Dar.BoundaryPositions
public import Dar.PerturbedCompare
public import Dar.MaximumSet
public import Dar.PerturbedIntersection

@[expose] public section

/-!
# Maximizing intersections for inward variations

The new intersection is contained in a translate of each original
summand. Its volume tends to one, even if the maximizing translation
is not unique.
-/

open MeasureTheory Set Metric ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary
open Competitor Cut Perturbed

variable {n : ℕ} {K L C : ConvexBody (E n)} {F G : U n × E n → ℝ}
    {μ ν : Measure (U n)}

structure Moving (K L : ConvexBody (E n)) (F G : U n × E n → ℝ) where
  t : ℕ → ℝ
  z : ℕ → E n
  W : ℕ → ConvexBody (E n)
  pos : ∀ i, 0 < t i
  tendsto : Tendsto t atTop (𝓝 0)
  full : ∀ i, (interior (W i : Set (E n))).Nonempty
  inside : ∀ i, (W i : Set (E n)) ⊆ (K : Set (E n)) ∩ (z i +ᵥ (L : Set (E n)))
  left : ∀ i, ∀ x ∈ W i, x ∈ varySet K F (t i)
  right : ∀ i, ∀ x ∈ W i, x - z i ∈ varySet L G (t i)
  maximal : ∀ i, ∀ a : E n, volume.real ((vary K F (t i) : Set (E n)) ∩
    (a +ᵥ (vary L G (t i) : Set (E n)))) ≤ volume.real (W i : Set (E n))
  limit : Tendsto (fun i => volume.real (W i : Set (E n))) atTop (𝓝 1)

theorem moving_exists (hn : 2 ≤ n) (h : Normalized K L)
    (hK : (0 : E n) ∈ interior (K : Set (E n))) (hL : (0 : E n) ∈ interior (L : Set (E n)))
    (hf : Test F) (hg : Test G) : Nonempty (Moving K L F G) := by
  obtain ⟨A,_,ha⟩ := eventually_vary hK hf
  obtain ⟨B,_,hb⟩ := eventually_vary hL hg
  have h₀ : 𝓝[>] (0 : ℝ) ≤ 𝓝[≥] 0 := nhdsWithin_mono _ Ioi_subset_Ici_self
  have hs (i : ℕ) : ∃ t : ℝ, 0 < t ∧ t < 1 / ((i:ℝ)+1) ∧
      (vary K F t : Set (E n)) = varySet K F t ∧
      (vary L G t : Set (E n)) = varySet L G t ∧
      (interior (vary K F t : Set (E n))).Nonempty ∧
      (interior (vary L G t : Set (E n))).Nonempty := by
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 / ((i:ℝ)+1) :=
      (eventually_lt_nhds (by positivity : (0:ℝ) < 1 / ((i:ℝ)+1))).filter_mono nhdsWithin_le_nhds
    obtain ⟨t,ht,ht',ha',hb'⟩ := (hpos.and
      (hlt.and ((ha.filter_mono h₀).and (hb.filter_mono h₀)))).exists
    exact ⟨t,ht,ht',ha'.2.1,hb'.2.1,⟨0,ha'.2.2.2⟩,⟨0,hb'.2.2.2⟩⟩
  choose t ht ht' he he' hi hi' using hs
  have hl : Tendsto t atTop (𝓝 0) := squeeze_zero (fun i => (ht i).le)
    (fun i => (ht' i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  choose z b hp hu hm using fun i => exists_max_radius (by omega : 0 < n) (hi i) (hi' i)
  let D (i : ℕ) := (vary K F (t i) : Set (E n)) ∩ (z i +ᵥ (vary L G (t i) : Set (E n)))
  have hc (i : ℕ) : Convex ℝ (D i) :=
    (vary K F (t i)).convex.inter ((vary L G (t i)).convex.vadd _)
  have hc' (i : ℕ) : IsCompact (D i) :=
    (vary K F (t i)).isCompact.inter_right ((vary L G (t i)).isCompact.vadd _).isClosed
  have hd (i : ℕ) : (interior (D i)).Nonempty := by
    by_contra! hh
    have hv : volume (D i) = 0 := (hc i).addHaar_eq_zero_iff_interior_eq_empty.mpr hh
    have hw : 0 < volume.real (D i) := (hu i).symm ▸ pow_pos (hp i) _
    simp [Measure.real,hv] at hw
  let W (i : ℕ) : ConvexBody (E n) := ⟨D i,hc i,hc' i,(hd i).mono interior_subset⟩
  have hx (i : ℕ) : (W i : Set (E n)) ⊆ (K : Set (E n)) ∩ (z i +ᵥ (L : Set (E n))) := by
    rintro _ ⟨ha',y,hy,rfl⟩
    exact ⟨vary_subset K hf (ht i).le ha',y,vary_subset L hg (ht i).le hy,rfl⟩
  have hm' (i : ℕ) (a : E n) :
      volume.real ((vary K F (t i) : Set (E n)) ∩ (a +ᵥ (vary L G (t i) : Set (E n)))) ≤
        volume.real (W i : Set (E n)) := (hm i a).trans_eq (hu i).symm
  refine ⟨⟨t,z,W,ht,hl,hd,hx,?_,?_,hm',?_⟩⟩
  · intro i x hxi
    rw [← he i]
    exact hxi.1
  · rintro i _ ⟨_,y,hy,rfl⟩
    rw [← he' i]
    change z i + y - z i ∈ _
    rwa [add_sub_cancel_left]
  · have ht₀ : Tendsto t atTop (𝓝[≥] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall fun i => (ht i).le⟩
    have hlim := tendsto_inter_volume ((tendsto_vary hK hf).comp ht₀)
      ((tendsto_vary hL hg).comp ht₀)
    rw [h.unit] at hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    · exact fun i => by simpa only [Function.comp_apply,zero_vadd] using hm' i 0
    · exact fun i => (measureReal_mono (hx i)
        (K.isCompact.inter_right (L.isCompact.vadd _).isClosed).measure_lt_top.ne).trans
          (h.maximum (z i))

end Dar.Boundary
