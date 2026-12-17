module

public import Dar.SectionJoint
public import Dar.TransverseContinuity

@[expose] public section

/-!
# Passage from section identities to all parameters
-/

open TopologicalSpace Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

private theorem from_slices {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {O : Set (ℝ × Y)}
    (ho : IsOpen O) (p : ℝ × Y → Prop)
    (h : ∀ i, ∀ᵐ y : Y, (denseSeq ℝ i,y) ∈ O → p (denseSeq ℝ i,y)) :
    O ⊆ closure (O ∩ {z | p z}) := by
  intro z hz
  rw [mem_closure_iff]
  intro B hB hz'
  obtain ⟨i,⟨a,b⟩,h₁,rfl⟩ := (denseRange_denseSeq ℝ).exists_mem_open
    (isOpenMap_fst _ (hB.inter ho)) ((show (B ∩ O).Nonempty from ⟨z,hz',hz⟩).image Prod.fst)
  have hc : Continuous (Prod.mk (denseSeq ℝ i) : Y → ℝ × Y) :=
    continuous_const.prodMk continuous_id
  obtain ⟨y,hy,hy'⟩ := (Measure.dense_of_ae (h i)).exists_mem_open
    ((hB.inter ho).preimage hc) ⟨b,h₁⟩
  exact ⟨_,hy'.1,hy'.2,hy hy'.2⟩

private theorem log_all {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {j : ℕ} {O : Set X} {B : X → E j →L[ℝ] E j} {f : X → ℝ}
    (h : Transverse.Joint O B) (hf : ∀ z ∈ O, 0 < f z)
    (hd : ∀ i, ConcaveOn ℝ O
      (fun z => Real.log (f z * LinearMap.det (1 + |denseSeq ℝ i| • (B z).toLinearMap))))
    (t : ℝ) (ht : 0 ≤ t) :
    ConcaveOn ℝ O (fun z => Real.log (f z * LinearMap.det (1 + t • (B z).toLinearMap))) := by
  let H := fun z (a : ℝ) => Real.log (f z * LinearMap.det (1 + a • (B z).toLinearMap))
  have hl (z) (hz : z ∈ O) : ContinuousAt (H z) t := by
    have hm : Continuous (fun a : ℝ =>
        (ContinuousLinearMap.id ℝ (E j) + a • B z).det) :=
      ContinuousLinearMap.continuous_det.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    exact (tendsto_const_nhds.mul hm.continuousAt).log (mul_pos (hf z hz)
      (Wedge.positive_det (h.positive z hz).toLinearMap ht)).ne'
  obtain ⟨q,hq,hq'⟩ := mem_closure_iff_seq_limit.mp (denseRange_denseSeq ℝ t)
  have ht' : Tendsto (fun i => |q i|) atTop (𝓝 t) := by simpa [abs_of_nonneg ht] using hq'.abs
  refine ⟨h.convex,?_⟩
  intro x hx y hy a b ha hb hab
  have hc := h.convex hx hy ha hb hab
  refine le_of_tendsto_of_tendsto
    ((((hl x hx).tendsto.comp ht').const_smul a).add (((hl y hy).tendsto.comp ht').const_smul b))
    ((hl _ hc).tendsto.comp ht') ?_
  filter_upwards with i
  obtain ⟨k,hk⟩ := hq i
  dsimp only [Function.comp_apply]
  rw [←hk]
  exact (hd k).2 hx hy ha hb hab

variable {n j : ℕ} {F : Frame n j} {K L M Y : ConvexBody (E n)}
  {s t δ a : ℝ} {A : Set (U n)} {η : Measure (U n)}
  {f g : U n × (ℝ × F.Vᗮ) → ℝ}

theorem Good.operator_eq {u : U n} {q : F.Vᗮ}
    (hg : Good M Y u (F.locate M (u,q))) (hs : 0 < s) (hk : M = Y+s • unitBall n)
    (he : M = blend K L a) :
    F.Differentiated K L u (a,q) ∧
      F.operator K L u (a,q) = shape Y (F.locate M (u,q)) := by
  rw [he] at hk hg ⊢
  have hx : AtPoint (blend K L a) u (F.contact K L u (a,q)) (shape Y (F.locate
      (blend K L a) (u,q))) := ⟨Y,s,hs,hk,hg,rfl⟩
  exact ⟨⟨_,hx⟩,(Frame.operator_spec (z := (a,q)) (K := K) (L := L) (F := F) (u := u)
    ⟨_,hx⟩).unique hx⟩

namespace Site

variable [NeZero n] [NeZero j] [IsFiniteMeasure η]

set_option maxHeartbeats 700000 in
theorem sample_ae (h : Site F K L A δ) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hfull : ∀ u ∈ A, (interior (F.foot (K+L) u)).Nonempty)
    (hf : Law F K L A η 0 f) (ht : 0 ≤ t) (hg : Law F K L A η t g) (a : ℝ) :
    ∀ᵐ u ∂η, u ∈ A → ∀ᵐ q : F.Vᗮ, (a,q) ∈ F.domain K L u → 0 < f (u,a,q) →
      F.Differentiated K L u (a,q) ∧
      g (u,a,q) = f (u,a,q) * LinearMap.det (1 + t • (F.sample K L u (a,q)).toLinearMap) := by
  by_cases ha : a ∈ Ioo (0:ℝ) 1
  · obtain h₀ | ⟨u,hu⟩ := A.eq_empty_or_nonempty
    · simp [h₀]
    have hi := fun v hv => Frame.foot_full (hfull v hv) ha
    obtain ⟨q,hq⟩ := hi u hu
    have hb := (Frame.active_domain hs hk (h.positive u hu)
      ((Frame.mem_domain (F := F) (K := K) (L := L) (u := u) (z := (a,q))).mpr ⟨ha,hq⟩)).1.full
    have hd := mul_pos (sub_pos.mpr ha.2) hs
    have he := blend_parallel hs hk ha L
    filter_upwards [h.regular_ae hn hj ha hb hd he rfl hi hf,
      h.determinant_ae hn hj ha hb hd he rfl hi hf ht hg] with v hv hh hv'
    filter_upwards [hv hv',hh hv'] with y hy hy' hz hp
    obtain ⟨h₁,h₂⟩ := (hy hz hp).operator_eq hd he (K := K) (L := L) (a := a) rfl
    refine ⟨h₁,?_⟩
    rw [Frame.sample,h₂]
    exact hy' hz hp
  filter_upwards with u hu
  filter_upwards with y hy
  exact (ha (Frame.mem_domain.mp hy).1).elim



omit [NeZero n] [NeZero j] [IsFiniteMeasure η] in
private theorem sample_extend {u : U n}
    {B : ℝ × F.Vᗮ → E j →L[ℝ] E j}
    (hb : Transverse.Joint (F.domain K L u) B)
    (he : EqOn B (F.sample K L u) (F.domain K L u ∩ {z | F.Differentiated K L u z}))
    (hf : ContinuousOn (fun z => f (u,z)) (F.domain K L u))
    (hg : ContinuousOn (fun z => g (u,z)) (F.domain K L u))
    (hd : F.domain K L u ⊆ closure (F.domain K L u ∩
      {z | F.Differentiated K L u z ∧ g (u,z) = f (u,z) *
        LinearMap.det (1 + t • (F.sample K L u z).toLinearMap)})) :
    EqOn (fun z => g (u,z)) (fun z => f (u,z) *
      LinearMap.det (1 + t • (B z).toLinearMap)) (F.domain K L u) := by
  have h₁ : ContinuousOn (fun z => (ContinuousLinearMap.id ℝ _ + t • B z).det) (F.domain K L u) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (continuousOn_const.add ((continuousOn_const (c := t)).smul hb.continuous))
  intro z hz
  obtain ⟨s,hs,hs'⟩ := mem_closure_iff_seq_limit.mp (hd hz)
  have hm := (F.open_domain K L u).mem_nhds hz
  apply tendsto_nhds_unique ((hg.continuousAt hm).tendsto.comp hs')
  apply (((hf.mul h₁).continuousAt hm).tendsto.comp hs').congr'
  filter_upwards with i
  dsimp only [Function.comp_apply]
  rw [Pi.mul_apply,he ⟨(hs i).1,(hs i).2.1⟩]
  exact (hs i).2.2.symm

set_option maxHeartbeats 650000 in
theorem extend (h : Site F K L A δ) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hη : (joint (K+L)).map Prod.fst ≪ η)
    (hfull : ∀ u ∈ A, (interior (F.foot (K+L) u)).Nonempty)
    (hf : Law F K L A η 0 f) :
    ∀ᵐ u ∂η, u ∈ A → (∀ z ∈ F.domain K L u, 0 < f (u,z)) →
      ∃ B : ℝ × F.Vᗮ → E j →L[ℝ] E j, Transverse.Joint (F.domain K L u) B ∧
        EqOn B (F.sample K L u) (F.domain K L u ∩ {z | F.Differentiated K L u z}) ∧
        ∀ t : ℝ, 0 ≤ t → ConcaveOn ℝ (F.domain K L u)
          (fun z => Real.log (f (u,z) * LinearMap.det (1 + t • (B z).toLinearMap))) := by
  let r := fun i => |denseSeq ℝ i|
  have hr (i) : 0 ≤ r i := abs_nonneg _
  choose g hg using fun i => h.law hn hj hs hk hη (hr i)
  have hd (i) := ae_all_iff.mpr fun l => h.sample_ae hn hj hs hk hfull hf (hr i) (hg i) (denseSeq ℝ l)
  have hc (i) := h.log_concave hj hs hk (hg i)
  filter_upwards [hf.reg,ae_all_iff.mpr hd,ae_all_iff.mpr hc,
    ae_all_iff.mpr (fun i => (hg i).reg)] with u hu h₁ h₂ h₃ hA hp
  have hd' (i : ℕ) : F.domain K L u ⊆ closure (F.domain K L u ∩
      {z | F.Differentiated K L u z ∧ g i (u,z) = f (u,z) *
        LinearMap.det (1 + r i • (F.sample K L u z).toLinearMap)}) := by
    apply from_slices (F.open_domain K L u)
    intro l
    filter_upwards [h₁ i l hA] with q hq hz
    exact hq hz (hp _ hz)
  have hd₀ : F.domain K L u ⊆ closure (F.domain K L u ∩ {z | F.Differentiated K L u z}) :=
    (hd' 0).trans (closure_mono fun z hz => ⟨hz.1,hz.2.1⟩)
  obtain ⟨B,hb,he⟩ := Frame.joint_extension (h.transverse u hA) hd₀
  refine ⟨B,hb,he,log_all hb hp (fun i => ?_)⟩
  have hx := sample_extend hb he hu.1.continuousOn (h₃ i).1.continuousOn (hd' i)
  exact (h₂ i hA).congr fun z hz => congrArg Real.log (hx hz)

end Site
end Dar.Boundary.Chart
