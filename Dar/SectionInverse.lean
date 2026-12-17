module

public import Dar.SectionProduct

@[expose] public section

/-!
# The inverse section coordinates

On a transverse face the section index determines its point. This
gives a measurable inverse on the normal bundle, allowing us to
express the density of every parallel perturbation in the same
coordinates as the unperturbed measure.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart.Frame
open Competitor

variable {n j : ℕ} {F : Frame n j} {K Y : ConvexBody (E n)}
  {s t : ℝ} {A : Set (U n)} {u : U n} {x : E n} {q : F.Vᗮ}

noncomputable def locate (F : Frame n j) (K : ConvexBody (E n)) (p : U n × F.Vᗮ) : E n := by
  classical
  exact if h : InjOn F.index (exposed K p.1) ∧ p.2 ∈ F.foot K p.1 then h.2.choose else 0

theorem locate_spec (hi : InjOn F.index (exposed K u)) (hq : q ∈ F.foot K u) :
    F.locate K (u,q) ∈ exposed K u ∧ F.index (F.locate K (u,q)) = q := by
  rw [locate,dite_eq_left (show InjOn F.index (exposed K u) ∧ q ∈ F.foot K u from ⟨hi,hq⟩)]
  exact hq.choose_spec

theorem locate_eq (hi : InjOn F.index (exposed K u)) (hx : x ∈ exposed K u) :
    F.locate K (u,F.index x) = x := by
  obtain ⟨hy,he⟩ := locate_spec hi (q := F.index x) ⟨x,hx,rfl⟩
  exact hi hy hx he

theorem measurable_locate (F : Frame n j) (K : ConvexBody (E n)) : Measurable (F.locate K) := by
  classical
  let S := bundle K ∩ Prod.fst ⁻¹' {u | InjOn F.index (exposed K u)}
  have hs : MeasurableSet S :=
    (bundle_closed K).measurableSet.inter ((F.measurable_inj K).preimage measurable_fst)
  have hi : InjOn F.mark S := by
    rintro ⟨u,x⟩ ⟨hx,h⟩ ⟨v,y⟩ ⟨hy,_⟩ he
    obtain ⟨rfl,hxy⟩ := Prod.mk.inj he
    exact Prod.ext rfl (h hx hy hxy)
  intro D hD
  have he : F.locate K ⁻¹' D = F.mark '' (S ∩ Prod.snd ⁻¹' D) ∪
      (F.mark '' S)ᶜ ∩ (fun _ : U n × F.Vᗮ => (0:E n)) ⁻¹' D := by
    ext p
    constructor
    · intro hp
      by_cases h : p ∈ F.mark '' S
      · obtain ⟨⟨u,x⟩,⟨hx,h'⟩,rfl⟩ := h
        left
        refine ⟨(u,x),⟨⟨hx,h'⟩,?_⟩,rfl⟩
        change F.locate K (u,F.index x) ∈ D at hp
        rwa [locate_eq h' hx] at hp
      · right
        have hn : ¬(InjOn F.index (exposed K p.1) ∧ p.2 ∈ F.foot K p.1) := by
          rintro ⟨hu,y,hy,he⟩
          exact h ⟨(p.1,y),⟨hy,hu⟩,Prod.ext rfl he⟩
        exact ⟨h,by simpa only [mem_preimage,locate,dite_eq_right hn] using hp⟩
    · rintro (⟨⟨u,x⟩,⟨⟨hx,h'⟩,hd⟩,rfl⟩|⟨hn,hz⟩)
      · change F.locate K (u,F.index x) ∈ D
        rw [locate_eq h' hx]
        exact hd
      · have h : ¬(InjOn F.index (exposed K p.1) ∧ p.2 ∈ F.foot K p.1) := by
          rintro ⟨hu,y,hy,he⟩
          exact hn ⟨(p.1,y),⟨hy,hu⟩,Prod.ext rfl he⟩
        change F.locate K p ∈ D
        rw [locate,dite_eq_right h]
        exact hz
  rw [he]
  exact ((hs.inter (hD.preimage measurable_snd)).image_of_measurable_injOn F.measurable_mark
    (hi.mono inter_subset_left)).union
      ((hs.image_of_measurable_injOn F.measurable_mark hi).compl.inter (hD.preimage measurable_const))

noncomputable def unmark (F : Frame n j) (K : ConvexBody (E n)) (p : U n × F.Vᗮ) :=
  (p.1,F.locate K p)

theorem measurable_unmark (F : Frame n j) (K : ConvexBody (E n)) :
    Measurable (F.unmark K) :=
  measurable_fst.prodMk (F.measurable_locate K)

theorem mark_weighted {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    {μ : Measure X} {p : X → V} {q : V → X} (hp : Measurable p) (hq : Measurable q)
    (he : ∀ᵐ x ∂μ, q (p x) = x) {g f : X → ℝ≥0∞} (hg : Measurable g) (hf : Measurable f) :
    (μ.withDensity (g * f)).map p = ((μ.withDensity g).map p).withDensity (f ∘ q) := by
  ext S hs
  rw [withDensity_mul _ hg hf,Measure.map_apply hp hs,withDensity_apply _ (hp hs),
    withDensity_apply _ hs,setLIntegral_map hs (hf.comp hq) hp]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le he)] with x hx
  rw [Function.comp_apply,hx]

variable [NeZero n]

theorem unmark_ae (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (ha : MeasurableSet A) (hin : ∀ u ∈ A, InjOn F.index (exposed K u)) :
    ∀ᵐ z ∂(joint K).restrict (Prod.fst ⁻¹' A), F.unmark K (F.mark z) = z := by
  filter_upwards [ae_restrict_mem (ha.preimage measurable_fst),
    ae_restrict_of_ae (intrinsic_exposed_ae_joint hn hi hs hk)] with z hz hx
  exact Prod.ext rfl (locate_eq (hin z.1 hz) (intrinsicInterior_subset hx))

theorem marked_density (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (ha : MeasurableSet A) (hin : ∀ u ∈ A, InjOn F.index (exposed K u)) (t : ℝ) :
    F.marked K Y A t = (F.marked K Y A 0).withDensity
      (fun p => ENNReal.ofReal (F.determinant Y t (F.unmark K p))) := by
  have he : F.jacobian Y t =
      F.jacobian Y 0 * (fun z => ENNReal.ofReal (F.determinant Y t z)) := by
    ext z
    simp [jacobian,determinant]
  unfold marked
  rw [he]
  exact mark_weighted F.measurable_mark (F.measurable_unmark K) (unmark_ae hn hi hs hk ha hin)
    (F.measurable_jacobian Y 0) (F.measurable_determinant Y t).ennreal_ofReal

end Dar.Boundary.Chart.Frame
