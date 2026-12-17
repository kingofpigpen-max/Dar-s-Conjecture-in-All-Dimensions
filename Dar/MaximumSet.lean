module

public import Dar.CapCompact
public import Dar.CapDirection

@[expose] public section

/-!
# Maximizing translations

The first mixed volume comparison identifies every maximum intersection
as a translate of the original intersection. It also records the two
contact equalities after translation. In particular, the translation
of the second summand is orthogonal to the common contact span.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped RealInnerProductSpace Pointwise

namespace Dar.Cut
open Competitor Dar.Dual

variable {n : ℕ} {K L C : ConvexBody (E n)} {P : Bodies n}
variable {μ ν : Measure (U n)} {u : U n} {z : E n}

/-- Translations giving intersection volume one in the chosen normalization. -/
def maxSet (K L : ConvexBody (E n)) : Set (E n) :=
  {z | volume.real ((K : Set (E n)) ∩ (z +ᵥ (L : Set (E n)))) = 1}

theorem zero_mem_maxSet (pos : Position P K L C) : (0 : E n) ∈ maxSet K L := by
  simp only [maxSet,mem_ofPred_eq,zero_vadd,← pos.inter,pos.unit]

theorem tendsto_overlap_volume (K L : ConvexBody (E n)) {v : ℕ → E n}
    (hv : Tendsto v atTop (𝓝 z)) :
    Tendsto (fun i => volume.real ((K : Set (E n)) ∩ (v i +ᵥ (L : Set (E n))))) atTop
      (𝓝 (volume.real ((K : Set (E n)) ∩ (z +ᵥ (L : Set (E n)))))) := by
  have he (x : E n) : x +ᵥ L = ConvexBody.singleton x + L := by
    apply ConvexBody.ext
    rw [coe_vadd,coe_add,coe_singleton,singleton_add]
    rfl
  have ht : Tendsto (fun i => v i +ᵥ L) atTop (𝓝 (z +ᵥ L)) := by
    simp_rw [he]
    exact ((ConvexBody.isometry_singleton.continuous.tendsto z).comp hv).add tendsto_const_nhds
  simpa only [coe_vadd] using tendsto_inter_volume (tendsto_const_nhds (x := K)) ht

theorem isClosed_maxSet (K L : ConvexBody (E n)) : IsClosed (maxSet K L) := by
  apply isSeqClosed_iff_isClosed.mp
  intro v z h hz
  exact tendsto_nhds_unique (tendsto_overlap_volume K L hz)
    (tendsto_const_nhds.congr fun i => (show volume.real
      ((K : Set (E n)) ∩ (v i +ᵥ (L : Set (E n)))) = 1 from h i).symm)

private theorem max_interior (hz : z ∈ maxSet K L) :
    (interior ((K : Set (E n)) ∩ (z +ᵥ (L : Set (E n))))).Nonempty := by
  refine nonempty_iff_ne_empty.mpr fun he => ?_
  have h0 : volume ((K : Set (E n)) ∩ (z +ᵥ (L : Set (E n)))) = 0 :=
    (K.convex.inter (L.convex.vadd z)).addHaar_eq_zero_iff_interior_eq_empty.mpr he
  simp [maxSet,Measure.real,h0] at hz

theorem isCompact_maxSet (_pos : Position P K L C) : IsCompact (maxSet K L) := by
  let d (xy : E n × E n) := xy.1 - xy.2
  have h : IsCompact (d '' ((K : Set (E n)) ×ˢ (L : Set (E n)))) :=
    (K.isCompact.prod L.isCompact).image (continuous_fst.sub continuous_snd)
  apply h.of_isClosed_subset (isClosed_maxSet K L)
  intro z hz
  obtain ⟨x,hx,y,hy,he⟩ := (max_interior hz).mono interior_subset
  exact ⟨(x,y),⟨hx,hy⟩,sub_eq_of_eq_add he.symm⟩

private theorem share_eq (hn : 0 < n) (hc : Contacts K L C μ ν) :
    pair μ K + pair ν L = 1 := by
  have := hc.finite
  have := hc.symm.finite
  have he := pair_self hn hc.inside
  rw [hc.unit,hc.split,Dual.pair_add] at he
  unfold pair at he
  rw [integral_congr_ae hc.left,integral_congr_ae hc.right] at he
  exact he

/-- The translating vector of the maximal intersection annihilates
the first contact directions. The remaining displacement annihilates
the second ones. -/
theorem max_translate (hn : 2 ≤ n) (hc : Contacts K L C μ ν) (hz : z ∈ maxSet K L) :
    ∃ a : E n, a +ᵥ (C : Set (E n)) = (K : Set (E n)) ∩ (z +ᵥ (L : Set (E n))) ∧
      (∀ᵐ v ∂μ, ⟪a,v.val⟫ = 0) ∧ (∀ᵐ v ∂ν, ⟪z-a,v.val⟫ = 0) := by
  have hn' : 0 < n := by omega
  have hi := max_interior hz
  let W : ConvexBody (E n) := ⟨_,K.convex.inter (L.convex.vadd z),
    K.isCompact.inter_right (L.isCompact.vadd z).isClosed,hi.mono interior_subset⟩
  have hv : volume.real (W : Set (E n)) = 1 := hz
  have he : size W * size C ^ (n-1) = pair μ K + pair ν L := by
    rw [share_eq hn' hc,size,size,hv,hc.unit,Real.one_rpow,one_pow,one_mul]
  obtain ⟨⟨a,ha⟩,hμ,hν⟩ := pure_comparison_eq (X := K) (Y := L) (z := z) (Z := W)
    hn ⟨0,hc.inside⟩ (split_area hn' hc) hc.balance rfl hi (hv.trans hc.unit.symm) he
  rw [ha] at hμ hν
  refine ⟨a,?_,?_,?_⟩
  · rw [← coe_vadd,← ha]
    rfl
  · filter_upwards [hμ,hc.left] with v hv hv'
    unfold h at hv hv'
    rw [innerSupportFun_vadd,hv'] at hv
    linarith only [hv]
  · filter_upwards [hν,hc.right] with v hv hv'
    unfold h at hv hv'
    rw [innerSupportFun_vadd,innerSupportFun_vadd,hv'] at hv
    rw [inner_sub_left,add_right_cancel hv,sub_self]

theorem convex_maxSet (hn : 2 ≤ n) (pos : Position P K L C) (hc : Contacts K L C μ ν) :
    Convex ℝ (maxSet K L) := by
  intro z hz w hw s t hs ht hst
  obtain ⟨a,ha,_⟩ := max_translate hn hc hz
  obtain ⟨b,hb,_⟩ := max_translate hn hc hw
  have hsub : (s • a + t • b) +ᵥ (C : Set (E n)) ⊆
      (K : Set (E n)) ∩ ((s • z + t • w) +ᵥ (L : Set (E n))) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨h₁,y,hy,he⟩ := ha.subset (mem_vadd_set.mpr ⟨x,hx,rfl⟩)
    obtain ⟨h₂,v,hv,hf⟩ := hb.subset (mem_vadd_set.mpr ⟨x,hx,rfl⟩)
    have hlin : (s • a + t • b) +ᵥ x = s • (a +ᵥ x) + t • (b +ᵥ x) := by
      simp only [vadd_eq_add,smul_add]
      rw [add_add_add_comm (s • a) (s • x),← add_smul,hst,one_smul]
    dsimp only
    rw [hlin]
    exact ⟨K.convex h₁ h₂ hs ht hst,_,L.convex hy hv hs ht hst,by
      rw [← he,← hf]
      simp only [vadd_eq_add,smul_add]
      exact add_add_add_comm _ _ _ _⟩
  have hh := measureReal_mono (μ := volume) hsub
    (K.isCompact.inter_right (L.isCompact.vadd _).isClosed).measure_lt_top.ne
  rw [Measure.real,measure_vadd,← Measure.real,pos.unit] at hh
  exact le_antisymm (pos.maximum _) hh

noncomputable def maxBody (hn : 2 ≤ n) (pos : Position P K L C)
    (hc : Contacts K L C μ ν) : ConvexBody (E n) :=
  ⟨maxSet K L,convex_maxSet hn pos hc,isCompact_maxSet pos,⟨0,zero_mem_maxSet pos⟩⟩

@[simp] theorem coe_maxBody (hn : 2 ≤ n) (pos : Position P K L C)
    (hc : Contacts K L C μ ν) : (maxBody hn pos hc : Set (E n)) = maxSet K L := rfl

private theorem orthogonal_of_ae {d a : E n} {σ : Measure (U n)}
    (he : ∀ᵐ v ∂σ, ⟪a,v.val⟫ = 0) (hd : d ∈ Submodule.span ℝ (Subtype.val '' σ.support)) :
    ⟪a,d⟫ = 0 := by
  have ht : Continuous (fun v : U n => ⟪a,v.val⟫) :=
    continuous_const.inner continuous_subtype_val
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    exact Measure.support_subset_of_isClosed (isClosed_eq ht continuous_const) he hv
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right,hx,hy,add_zero]
  | smul t x _ hx => rw [real_inner_smul_right,hx,mul_zero]

/-- Every maximizing translation is perpendicular to both contact
spans' intersection. -/
theorem maxSet_orthogonal (hn : 2 ≤ n) (_pos : Position P K L C)
    (hc : Contacts K L C μ ν) (hz : z ∈ maxSet K L) {d : E n}
    (hμ : d ∈ Submodule.span ℝ (Subtype.val '' μ.support))
    (hν : d ∈ Submodule.span ℝ (Subtype.val '' ν.support)) : ⟪z,d⟫ = 0 := by
  obtain ⟨a,_,ha,hb⟩ := max_translate hn hc hz
  have he := orthogonal_of_ae hb hν
  rwa [inner_sub_left,orthogonal_of_ae ha hμ,sub_zero] at he

theorem h_add_maxBody (hn : 2 ≤ n) (pos : Position P K L C) (hc : Contacts K L C μ ν)
    (hμ : u.val ∈ Submodule.span ℝ (Subtype.val '' μ.support))
    (hν : u.val ∈ Submodule.span ℝ (Subtype.val '' ν.support)) :
    h (L + maxBody hn pos hc) u = h L u := by
  obtain ⟨z,hz,he⟩ := (maxBody hn pos hc).exists_mem_inner_eq_innerSupportFun u.val
  rw [h,innerSupportFun_add,← he,maxSet_orthogonal hn pos hc hz hμ hν,add_zero]
  rfl

variable {pos : Position P K L C}

/-- Deleting fractions p from the two summands loses at most the sum
of the two deleted volumes from the overlap at zero. -/
theorem lower_overlap_bound {v : U n} {p : Ioo (0 : ℝ) 1}
    (B : CutPiece pos (-v) (other p)) :
    1 - p.val * (volume.real P.K + volume.real P.L) ≤
      volume.real ((K : Set (E n)) ∩ (B.z +ᵥ (L : Set (E n)))) := by
  have hx : (B.X : Set (E n)) ⊆ K := by rw [B.left]; exact fun _ h => h.1
  have hy : (B.Y : Set (E n)) ⊆ L := by rw [B.right]; exact fun _ h => h.1
  have hs : (C : Set (E n)) \ ((B.X : Set (E n)) ∩ (B.Y : Set (E n))) ⊆
      ((K : Set (E n)) \ B.X) ∪ ((L : Set (E n)) \ B.Y) := by
    rw [pos.inter]
    intro x
    simp only [Set.mem_sdiff,mem_union,mem_inter_iff]
    tauto
  have ht := (measureReal_mono (μ := volume) hs
    (measure_union_ne_top (measure_ne_top_of_subset sdiff_subset K.isCompact.measure_lt_top.ne)
      (measure_ne_top_of_subset sdiff_subset L.isCompact.measure_lt_top.ne))).trans
    (measureReal_union_le _ _)
  have hi : (B.X : Set (E n)) ∩ (B.Y : Set (E n)) ⊆ C :=
    (inter_subset_inter hx hy).trans pos.inter.symm.subset
  rw [measureReal_sdiff hi (B.X.isCompact.inter B.Y.isCompact).measurableSet
    C.isCompact.measure_lt_top.ne,measureReal_sdiff hx B.X.isCompact.measurableSet
    K.isCompact.measure_lt_top.ne,measureReal_sdiff hy B.Y.isCompact.measurableSet
    L.isCompact.measure_lt_top.ne,pos.unit,pos.left,pos.right,B.volX,B.volY] at ht
  simp only [other] at ht
  have h0 := B.maximum 0
  rw [zero_vadd] at h0
  have hz : (B.Z : Set (E n)) ⊆ (K : Set (E n)) ∩ (B.z +ᵥ (L : Set (E n))) := by
    rw [B.inter]
    exact inter_subset_inter hx (Set.vadd_set_subset_vadd_set_iff.mpr hy)
  have hu := measureReal_mono (μ := volume) hz
    (K.isCompact.inter_right (L.isCompact.vadd _).isClosed).measure_lt_top.ne
  rw [B.volume] at hu
  linarith only [ht,h0,hu]

/-- Every cluster point of the maximizing translations of complementary
caps maximizes the full overlap. -/
theorem limit_mem_maxSet {v : ℕ → U n} {p : ℕ → Ioo (0 : ℝ) 1}
    (B : ∀ i, CutPiece pos (-(v i)) (other (p i)))
    (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0))
    (hz : Tendsto (fun i => (B i).z) atTop (𝓝 z)) :
    z ∈ maxSet K L := by
  have ht := (hp.mul_const (volume.real P.K + volume.real P.L)).const_sub 1
  rw [zero_mul,sub_zero] at ht
  exact le_antisymm (pos.maximum z) (le_of_tendsto_of_tendsto' ht
    (tendsto_overlap_volume K L hz) fun i => lower_overlap_bound (B i))

/-- A convergent subsequence of the lower translations always exists. -/
theorem lower_subseq {v : ℕ → U n} {p : ℕ → Ioo (0 : ℝ) 1}
    (B : ∀ i, CutPiece pos (-(v i)) (other (p i)))
    (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0)) :
    ∃ (z : E n) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun i => (B (φ i)).z) atTop (𝓝 z) ∧
      z ∈ maxSet K L := by
  let d (xy : E n × E n) := xy.1 - xy.2
  have h : IsCompact (d '' ((K : Set (E n)) ×ˢ (L : Set (E n)))) :=
    (K.isCompact.prod L.isCompact).image (continuous_fst.sub continuous_snd)
  have hmem (i : ℕ) : (B i).z ∈ d '' ((K : Set (E n)) ×ˢ (L : Set (E n))) := by
    obtain ⟨w,hw⟩ := (B i).Z.nonempty
    obtain ⟨hx,y,hy,he⟩ := (B i).inter.subset hw
    rw [(B i).left] at hx
    rw [(B i).right] at hy
    exact ⟨(w,y),⟨hx.1,hy.1⟩,sub_eq_of_eq_add he.symm⟩
  obtain ⟨z,_,φ,hφ,hz⟩ := h.tendsto_subseq hmem
  exact ⟨z,φ,hφ,hz,limit_mem_maxSet (v := v ∘ φ) (p := p ∘ φ) (fun i => B (φ i))
    (hp.comp hφ.tendsto_atTop) hz⟩

end Dar.Cut
