module

public import Dar.SectionDense

@[expose] public section

/-!
# A common family of lines in the section parameters

For each fixed mixing parameter, Fubini gives almost every transverse
coordinate a measurable representative of the rank of the sample operator.
One can choose a countable dense family of pairs such that this conclusion
holds at all rational points of the corresponding affine lines.
-/

open TopologicalSpace Set ConvexBody Filter Topology MeasureTheory Module
open scoped Pointwise RealInnerProductSpace NNReal ENNReal

namespace Dar.Boundary.Chart

open Competitor

private theorem rank_measurable (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] :
    Measurable (fun T : X →L[ℝ] X => finrank ℝ (LinearMap.range T.toLinearMap)) := by
  have hm (k : ℕ) : MeasurableSet {T : X →L[ℝ] X | k ≤ finrank ℝ (LinearMap.range T.toLinearMap)} := by
    have he : {T : X →L[ℝ] X | k ≤ finrank ℝ (LinearMap.range T.toLinearMap)} =
        {T : X →L[ℝ] X | (k : Cardinal) ≤ T.toLinearMap.rank} := by
      ext T
      simp only [mem_ofPred_eq,LinearMap.rank,← Module.finrank_eq_rank]
      exact_mod_cast Iff.rfl
    rw [he]
    exact (isOpen_setOfPred_nat_le_rank k).measurableSet
  apply measurable_to_countable'
  intro k
  convert (hm k).diff (hm (k+1)) using 1
  ext T
  simp only [mem_preimage,mem_singleton_iff,Set.mem_sdiff,mem_ofPred_eq]
  omega

private theorem dense_pairs {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : ℝ × Y → Prop) (h : ∀ a : ℝ, ∀ᵐ y : Y, P (a,y)) :
    ∃ p : ℕ → (ℝ × Y) × (ℝ × Y), DenseRange p ∧
      ∀ i (t : ℚ), P ((1-(t:ℝ)) • (p i).1 + (t:ℝ) • (p i).2) := by
  let S := {z : (ℝ × Y) × (ℝ × Y) | ∀ t : ℚ, P ((1-(t:ℝ)) • z.1 + (t:ℝ) • z.2)}
  have hd : Dense S := by
    rintro ⟨⟨a,x⟩,⟨b,y⟩⟩
    rw [mem_closure_iff]
    intro B hB hz
    have hx : Continuous (fun q : Y => ((a,q),(b,y))) := by fun_prop
    obtain ⟨u,hu,hu'⟩ := (Measure.dense_of_ae (h a)).exists_mem_open
      (hB.preimage hx) ⟨x,hz⟩
    have hh : ∀ᵐ v : Y, ((a,u),(b,v)) ∈ S := by
      apply ae_all_iff.mpr
      intro t
      by_cases ht : (t : ℝ) = 0
      · filter_upwards with v
        simpa only [ht,sub_zero,one_smul,zero_smul,add_zero] using (show P (a,u) from hu)
      have hq := ((quasiMeasurePreserving_add_left volume ((1-(t:ℝ)) • u)).comp
        (Measure.quasiMeasurePreserving_smul volume ht)).ae (h ((1-(t:ℝ))*a+(t:ℝ)*b))
      exact hq
    have hy : Continuous (fun q : Y => ((a,u),(b,q))) := by fun_prop
    obtain ⟨v,hv,hv'⟩ := (Measure.dense_of_ae hh).exists_mem_open
      (hB.preimage hy) ⟨y,hu'⟩
    exact ⟨_,hv',hv⟩
  have : Nonempty S := hd.nonempty.to_subtype
  exact ⟨_,hd.denseRange_val.comp (denseRange_denseSeq S) continuous_subtype_val,
    fun i => (denseSeq S i).property⟩

variable {n j : ℕ} {F : Frame n j} {K L Y : ConvexBody (E n)}
  {s δ : ℝ} {A : Set (U n)} {η : Measure (U n)}
  {f : U n × (ℝ × F.Vᗮ) → ℝ}

namespace Frame

theorem measurable_sectionRank (F : Frame n j) (M Y : ConvexBody (E n)) (q : F.Vᗮ) :
    Measurable (fun u : U n =>
      finrank ℝ (LinearMap.range (F.sectionShape u (shape Y (F.locate M (u,q)))).toLinearMap)) := by
  have h₁ := F.continuous_compressed.measurable.comp
    (F.measurable_direction.prodMk ((measurable_shape Y).comp
      ((F.measurable_locate M).comp (measurable_id.prodMk (measurable_const (a := q))))))
  have h₂ : Measurable (fun u : U n => ‖F.part u.val‖⁻¹) := by fun_prop
  exact (rank_measurable (E j)).comp (h₂.smul h₁)

end Frame

namespace Site
variable [NeZero n] [NeZero j] [IsFiniteMeasure η]

set_option maxHeartbeats 470000 in
theorem sample_rank (h : Site F K L A δ) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hfull : ∀ u ∈ A, (interior (F.foot (K+L) u)).Nonempty)
    (hf : Law F K L A η 0 f) (a : ℝ) :
    ∀ᵐ q : F.Vᗮ, ∃ R : U n → ℕ, Measurable R ∧ ∀ᵐ u ∂η, u ∈ A →
      (a,q) ∈ F.domain K L u → 0 < f (u,a,q) →
        F.Differentiated K L u (a,q) ∧
        R u = finrank ℝ (LinearMap.range (F.sample K L u (a,q)).toLinearMap) := by
  by_cases ha : a ∈ Ioo (0:ℝ) 1
  · obtain h₀ | ⟨u,hu⟩ := A.eq_empty_or_nonempty
    · filter_upwards with q
      exact ⟨fun _ => 0,measurable_const,Eventually.of_forall fun _ hv => (h₀ ▸ hv : _ ∈ (∅ : Set (U n))).elim⟩
    have hi := fun v hv => Frame.foot_full (hfull v hv) ha
    obtain ⟨q,hq⟩ := hi u hu
    have hb := (Frame.active_domain hs hk (h.positive u hu)
      ((Frame.mem_domain (F := F) (K := K) (L := L) (u := u) (z := (a,q))).mpr ⟨ha,hq⟩)).1.full
    have hd := mul_pos (sub_pos.mpr ha.2) hs
    have he := blend_parallel hs hk ha L
    let M := blend K L a
    let B := blend Y L a
    let P (u : U n) (q : F.Vᗮ) := (u,q) ∈ F.zone K L A a → 0 < f (u,a,q) →
      Good M B u (F.locate M (u,q))
    have hm : MeasurableSet {x : U n × F.Vᗮ | P x.1 x.2} := by
      have h' : Measurable (fun x : U n × F.Vᗮ => f (x.1,a,x.2)) :=
        hf.meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      have h₁ : MeasurableSet {x : U n × F.Vᗮ | x ∈ F.zone K L A a} :=
        F.measurable_zone K L h.meas a
      have h₂ : MeasurableSet {x : U n × F.Vᗮ | 0 < f (x.1,a,x.2)} :=
        measurableSet_lt measurable_const h'
      have h₃ : MeasurableSet {x : U n × F.Vᗮ | Good M B x.1 (F.locate M x)} :=
        by simpa only [Set.preimage_ofPred_eq,Frame.unmark] using
          (measurable_good M B).preimage (F.measurable_unmark M)
      exact h₁.imp (h₂.imp h₃)
    have hv : ∀ᵐ u ∂η, ∀ᵐ q : F.Vᗮ, P u q := by
      filter_upwards [h.regular_ae hn hj ha hb hd he rfl hi hf] with v hv'
      by_cases hA : v ∈ A
      · filter_upwards [hv' hA] with z hz hZ
        exact hz hZ.2
      exact Eventually.of_forall fun _ hZ => (hA hZ.1).elim
    filter_upwards [(Measure.ae_ae_comm (p := P) hm).mp hv] with z hz
    refine ⟨_,F.measurable_sectionRank M B z,?_⟩
    filter_upwards [hz] with v hv' hA hz' hp
    obtain ⟨h₁,h₂⟩ := (hv' ⟨hA,hz'⟩ hp).operator_eq hd he (K := K) (L := L) (a := a) rfl
    refine ⟨h₁,?_⟩
    rw [Frame.sample,h₂]
  filter_upwards with q
  exact ⟨fun _ => 0,measurable_const,
    Eventually.of_forall fun _ _ hz => (ha (Frame.mem_domain.mp hz).1).elim⟩

theorem lines (h : Site F K L A δ) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hfull : ∀ u ∈ A, (interior (F.foot (K+L) u)).Nonempty)
    (hf : Law F K L A η 0 f) :
    ∃ p : ℕ → (ℝ × F.Vᗮ) × (ℝ × F.Vᗮ), DenseRange p ∧
      ∀ i (t : ℚ), ∃ R : U n → ℕ, Measurable R ∧ ∀ᵐ u ∂η, u ∈ A →
        let z := (1-(t:ℝ)) • (p i).1 + (t:ℝ) • (p i).2
        z ∈ F.domain K L u → 0 < f (u,z) → F.Differentiated K L u z ∧
          R u = finrank ℝ (LinearMap.range (F.sample K L u z).toLinearMap) := by
  let P (z : ℝ × F.Vᗮ) := ∃ R : U n → ℕ, Measurable R ∧ ∀ᵐ u ∂η, u ∈ A →
    z ∈ F.domain K L u → 0 < f (u,z) → F.Differentiated K L u z ∧
      R u = finrank ℝ (LinearMap.range (F.sample K L u z).toLinearMap)
  exact dense_pairs P (h.sample_rank hn hj hs hk hfull hf)

end Site
end Dar.Boundary.Chart
