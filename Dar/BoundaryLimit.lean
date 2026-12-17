module

public import Dar.BoundarySequence

@[expose] public section

/-!
# The position of the limiting intersection

Compactness gives a subsequence of maximizing translations and
intersections. Equality of the two volumes identifies the limiting
body, including the required contact equalities for the translations.
-/

open MeasureTheory Set Metric ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary
open Competitor Cut Perturbed

variable {n : ℕ} {K L C : ConvexBody (E n)} {F G : U n × E n → ℝ}
    {μ ν : Measure (U n)}

variable (M : Moving K L F G)

private theorem moving_shift {z : ℕ → E n} {W : ℕ → ConvexBody (E n)}
    {a : E n} {X : ConvexBody (E n)} (hz : Tendsto z atTop (𝓝 a))
    (hw : Tendsto W atTop (𝓝 X)) :
    Tendsto (fun i => z i +ᵥ W i) atTop (𝓝 (a +ᵥ X)) := by
  have he (x : E n) (Y : ConvexBody (E n)) : x +ᵥ Y = ConvexBody.singleton x + Y := by
    apply ConvexBody.ext
    rw [coe_vadd,coe_add,coe_singleton,singleton_add]
    rfl
  simp_rw [he]
  exact ((ConvexBody.isometry_singleton.continuous.tendsto a).comp hz).add hw

theorem Moving.limit_position (hn : 2 ≤ n) (h : Normalized K L) (hc : Contacts K L C μ ν) :
    ∃ (φ : ℕ → ℕ) (a z : E n), StrictMono φ ∧ (a,a-z) ∈ positions K L C ∧
      Tendsto (fun i => M.z (φ i)) atTop (𝓝 z) ∧
      Tendsto (fun i => -a +ᵥ M.W (φ i)) atTop (𝓝 C) ∧
      (∀ᵐ u ∂μ, ⟪a,u.val⟫ = 0) ∧ (∀ᵐ u ∂ν, ⟪z-a,u.val⟫ = 0) := by
  have hdiff := (K.isCompact.prod L.isCompact).image
    (show Continuous (fun p : E n × E n => p.1-p.2) by fun_prop)
  have hd (i : ℕ) : M.z i ∈ (fun p : E n × E n => p.1-p.2) ''
      ((K : Set (E n)) ×ˢ (L : Set (E n))) := by
    obtain ⟨x,hx⟩ := (M.W i).nonempty
    obtain ⟨hk,y,hy,he⟩ := M.inside i hx
    exact ⟨(x,y),⟨hk,hy⟩,sub_eq_of_eq_add he.symm⟩
  have hw (i : ℕ) : (M.W i : Set (E n)) ⊆ K := (M.inside i).trans inter_subset_left
  obtain ⟨⟨z,X⟩,⟨_,hx⟩,φ,hφ,hl⟩ := (hdiff.prod
    (ConvexBody.isCompact_setOf_subset K.isCompact)).tendsto_subseq
      (x := fun i => (M.z i,M.W i)) (fun i => ⟨hd i,hw i⟩)
  have hz : Tendsto (fun i => M.z (φ i)) atTop (𝓝 z) := hl.fst_nhds
  have ht : Tendsto (fun i => M.W (φ i)) atTop (𝓝 X) := hl.snd_nhds
  have hleft : (X : Set (E n)) ⊆ K := hx
  have hright : (↑(-z +ᵥ X) : Set (E n)) ⊆ L := by
    apply (ConvexBody.isCompact_setOf_subset L.isCompact).isClosed.mem_of_tendsto
      (moving_shift hz.neg ht)
    apply Eventually.of_forall
    intro i x hxi
    rw [coe_vadd] at hxi
    obtain ⟨y,hy,rfl⟩ := hxi
    obtain ⟨w,hw',he⟩ := (M.inside (φ i) hy).2
    change -M.z (φ i) + y ∈ L
    rw [← he]
    simpa using hw'
  have hs : (X : Set (E n)) ⊆ (K : Set (E n)) ∩ (z +ᵥ (L : Set (E n))) := by
    rw [coe_vadd] at hright
    exact fun x hx => ⟨hleft hx,_,hright ⟨x,hx,rfl⟩,add_neg_cancel_left z x⟩
  have hv : volume.real (X : Set (E n)) = 1 :=
    tendsto_nhds_unique ((continuous_volume_real.tendsto X).comp ht)
      (M.limit.comp hφ.tendsto_atTop)
  have hi : (interior (X : Set (E n))).Nonempty := by
    by_contra! he
    have h0 : volume (X : Set (E n)) = 0 := X.convex.addHaar_eq_zero_iff_interior_eq_empty.mpr he
    simp [Measure.real,h0] at hv
  have he : (X : Set (E n)) = (K : Set (E n)) ∩ (z +ᵥ (L : Set (E n))) :=
    PaperLib.Convex.eq_of_subset_of_volume_real_le X.isClosed (K.convex.inter (L.convex.vadd z))
      hi hs (K.isCompact.inter (L.isCompact.vadd _)).isBounded ((h.maximum z).trans_eq hv.symm)
  have hm : z ∈ maxSet K L := by rw [maxSet,mem_ofPred_eq,← he,hv]
  obtain ⟨a,ha,h₁,h₂⟩ := max_translate hn hc hm
  refine ⟨φ,a,z,hφ,?_,hz,?_,h₁,h₂⟩
  · intro x hx'
    obtain ⟨hk,y,hy,he'⟩ := ha.subset (mem_vadd_set.mpr ⟨x,hx',rfl⟩)
    have he'' : z + y = a + x := he'
    change x+a ∈ K ∧ x+(a-z) ∈ L
    rw [add_comm x a,show x+(a-z) = y by rw [← add_sub_assoc,add_comm x a,← he'']; abel]
    exact ⟨hk,hy⟩
  · have hx' : X = a +ᵥ C := by
      apply ConvexBody.ext
      rw [coe_vadd,he,ha]
    simpa only [hx',← add_vadd,neg_add_cancel,zero_vadd] using WidthFrame.translate_tendsto ht (-a)

end Dar.Boundary
