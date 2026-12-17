module

public import Dar.SectionHorizontal

/-!
# Strong Cauchy estimate for the mixed entries

We apply the localized mixed derivative inequality to differences of
cutoff potentials. The cutoff is one on a neighborhood of the closed ball
on which the mixed Hessian will be tested.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal ContDiff

namespace Dar.Sections

open MixedDerivative

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D : Set X} {f : X → ℝ} {G : X → X} {E : Submodule ℝ X}
  {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X} {α C : ℝ}

namespace Cutoff

variable {g : X → ℝ}

omit [FiniteDimensional ℝ X] in
theorem local_sub (hf : Localized f) (hg : Localized g) : Localized (f - g) := by
  obtain ⟨_,ha⟩ := hf.lip
  obtain ⟨_,hb⟩ := hg.lip
  obtain ⟨_,hc⟩ := hf.deriv
  obtain ⟨_,hd⟩ := hg.deriv
  refine ⟨hf.compact.sub hg.compact,hf.diff.sub hg.diff,⟨_,ha.sub hb⟩,?_⟩
  rw [show fderiv ℝ (f - g) = fun x => fderiv ℝ f x - fderiv ℝ g x from
    funext (fun x => fderiv_sub (hf.diff x) (hg.diff x))]
  exact ⟨_,hc.sub hd⟩

variable [MeasurableSpace X] [BorelSpace X]

theorem swap (hf : Localized f) (v w : X) :
    partial₂ f v w =ᵐ[volume] partial₂ f w v := by
  obtain ⟨_,hl⟩ := hf.deriv
  filter_upwards [hl.ae_differentiableAt] with x hx
  have he (a b : X) : partial₂ f a b x = fderiv ℝ (fderiv ℝ f) x a b :=
    (((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x hx.hasFDerivAt).hasLineDerivAt a).lineDeriv
  rw [he,he]
  exact second_derivative_symmetric (fun y => (hf.diff y).hasFDerivAt) hx.hasFDerivAt v w

theorem difference (hf : Localized f) (hg : Localized g) (v w : X) :
    partial₂ (f - g) v w =ᵐ[volume] partial₂ f v w - partial₂ g v w := by
  obtain ⟨_,hl⟩ := hf.first_lip w
  obtain ⟨_,hm⟩ := hg.first_lip w
  have he : MixedDerivative.slope (f - g) w =
      MixedDerivative.slope f w - MixedDerivative.slope g w := by
    funext x
    unfold MixedDerivative.slope
    rw [fderiv_sub (hf.diff x) (hg.diff x)]
    rfl
  filter_upwards [hl.ae_differentiableAt,hm.ae_differentiableAt] with x hx hy
  rw [Pi.sub_apply,partial₂,partial₂,partial₂,he,(hx.sub hy).lineDeriv_eq_fderiv,
    fderiv_sub hx hy,hx.lineDeriv_eq_fderiv,hy.lineDeriv_eq_fderiv]
  rfl

variable {J : Type*} [Fintype J] [Nontrivial X]

theorem mixed [l.NeBot] (b : OrthonormalBasis J ℝ X) (S : Set J)
    {v w : J} (hv : v ∈ S) (hw : w ∉ S) {F : ι → X → ℝ}
    (ht : Tendsto h l (𝓝[>] (0:ℝ)))
    {A B : ℝ≥0∞} (ha : A ≠ ⊤) (hb : B ≠ ⊤)
    (hb' : ∀ᶠ i in l, Localized (F i) ∧
      (∀ j, eLpNorm (partial₂ (F i) (b j) (b w)) 1 volume ≤ A) ∧
      eLpNorm (partial₂ (F i) (b v) (b w)) 2 volume ≤ B)
    (hc : ∀ j ∈ S, Tendsto (fun p : ι × ι =>
      eLpNorm (partial₂ (F p.1) (b j) (b v) - partial₂ (F p.2) (b j) (b v)) 1 volume)
      (l ×ˢ l) (𝓝 0)) :
    Tendsto (fun p : ι × ι =>
      eLpNorm (partial₂ (F p.1) (b w) (b v) - partial₂ (F p.2) (b w) (b v)) (3/2) volume)
      (l ×ˢ l) (𝓝 0) := by
  classical
  let Good (i : ι) : Prop := 0 < h i ∧ Localized (F i) ∧
    (∀ j, eLpNorm (partial₂ (F i) (b j) (b w)) 1 volume ≤ A) ∧
    eLpNorm (partial₂ (F i) (b v) (b w)) 2 volume ≤ B
  have hg : ∀ᶠ i in l, Good i := (ht.eventually self_mem_nhdsWithin).and hb'
  obtain ⟨i₀,h₀⟩ := hg.exists
  let r (i : ι) := if Good i then i else i₀
  have hr (i) : Good (r i) := by unfold r; split <;> assumption
  have he : ∀ᶠ i in l, r i = i := hg.mono fun i hi => ite_eq_left hi
  let H (p : ι × ι) := F (r p.1) - F (r p.2)
  have hH (p : ι × ι) := local_sub (hr p.1).2.1 (hr p.2).2.1
  have hsub (p : ι × ι) (j k : J) (q : ℝ≥0∞) :
      eLpNorm (partial₂ (H p) (b j) (b k)) q volume =
      eLpNorm (partial₂ (F (r p.1)) (b j) (b k) - partial₂ (F (r p.2)) (b j) (b k)) q volume :=
    eLpNorm_congr_ae (difference (hr p.1).2.1 (hr p.2).2.1 _ _)
  have hδ : Tendsto (fun p : ι × ι => h (r p.1)) (l ×ˢ l) (𝓝 0) := by
    apply ((tendsto_nhdsWithin_iff.mp ht).1.comp tendsto_fst).congr'
    filter_upwards [he.prod_mk he] with p hp
    rw [hp.1]; rfl
  have hlim : Tendsto (fun p => eLpNorm (partial₂ (H p) (b v) (b w)) (3/2) volume)
      (l ×ˢ l) (𝓝 0) := by
    apply localized_limit b S hv hw (fun p => (hr p.1).1) hδ hH (M := (B+B).toReal)
    · intro p
      rw [hsub,ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hb,hb⟩)]
      exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add (hr p.1).2.2.2 (hr p.2).2.2.2)
    · intro j hj
      apply (hc j hj).congr'
      filter_upwards [he.prod_mk he] with p hp
      rw [hsub,hp.1,hp.2]
    intro j _
    refine ⟨A+A,ENNReal.add_ne_top.mpr ⟨ha,ha⟩,?_⟩
    intro p
    rw [hsub]
    exact (eLpNorm_sub_le le_rfl).trans (add_le_add ((hr p.1).2.2.1 j) ((hr p.2).2.2.1 j))
  apply hlim.congr'
  filter_upwards [he.prod_mk he] with p hp
  rw [eLpNorm_congr_ae (swap (hH p) (b v) (b w)),hsub,hp.1,hp.2]

end Cutoff

variable {J : Type*} [Fintype J] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
  {u : Ultrafilter ι}

theorem Scale.mixed_cauchy (s : Scale (u : Filter ι) E D f G h L α C)
    (hm : SmallMean D f (fderiv ℝ G) 0) (b : OrthonormalBasis J ℝ X) (S : Set J)
    (hb : ∀ j ∈ S, b j ∈ E) {v w : J} (hv : v ∈ S) (hw : w ∉ S)
    {r : ℝ} (hr : 0 < r) (hr' : r < α/8) :
    Tendsto (fun p : ι × ι => eLpNorm
      (partial₂ (potential f h L p.1) (b w) (b v) - partial₂ (potential f h L p.2) (b w) (b v))
      (3/2) (volume.restrict (closedBall (0:X) r)))
      ((u : Filter ι) ×ˢ (u : Filter ι)) (𝓝 0) := by
  obtain ⟨R,hR,hR'⟩ := exists_between hr'
  obtain ⟨t,ht,ht'⟩ := exists_between hR
  let χ : ContDiffBump (0:X) := ⟨t,R,hr.trans ht,ht'⟩
  let F (i) := (χ : X → ℝ) * potential f h L i
  obtain ⟨A,B,ha,ha',hq⟩ := s.moments χ hR'
  have hh : Tendsto (fun p : ι × ι =>
      eLpNorm (partial₂ (F p.1) (b w) (b v) - partial₂ (F p.2) (b w) (b v)) (3/2) volume)
      ((u : Filter ι) ×ˢ (u : Filter ι)) (𝓝 0) := by
    apply Cutoff.mixed b S hv hw s.small ha ha'
    · filter_upwards [hq] with i hi
      exact ⟨hi.1,fun j => (hi.2 _ _ (b.norm_eq_one j) (b.norm_eq_one w)).1,
        (hi.2 _ _ (b.norm_eq_one v) (b.norm_eq_one w)).2 (hb v hv)⟩
    intro j hj
    exact s.horizontal_cauchy hm χ hR' (b.norm_eq_one j) (b.norm_eq_one v) (hb j hj) (hb v hv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le) ?_
  intro p
  apply le_trans _ (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := closedBall (0:X) r)))
  apply le_of_eq
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  have hx' : dist x 0 < χ.rIn := (mem_closedBall.mp hx).trans_lt ht
  unfold F
  rw [Pi.sub_apply,Pi.sub_apply,Cutoff.inside χ _ hx',Cutoff.inside χ _ hx']

end Dar.Sections
