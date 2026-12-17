module

public import Dar.GraphLine

@[expose] public section

/-!
# Selecting matched normals

For each fixed list of parameters, split the set of normals by the
rank at one parameter and by integral bounds on two ratios of
densities. Differentiation of the indicator is required only at the
middle parameter, separately on the resulting countable family.
-/

open Set ConvexBody Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary.Chart
open Competitor Sections

variable {n j : ℕ} [NeZero j] {F : Frame n j} {K L Y : ConvexBody (E n)}
  {s : ℝ} {u v : U n} {x y z o : ℝ × F.Vᗮ}
  {B : ℝ × F.Vᗮ → E j →L[ℝ] E j}

variable {D A : Set (U n)} {δ : ℝ} {η : Measure (U n)}
  {f : U n × (ℝ × F.Vᗮ) → ℝ} {a b : ℝ × F.Vᗮ}

namespace Site

def AtParameter (F : Frame n j) (K L : ConvexBody (E n)) (A : Set (U n))
    (η : Measure (U n)) (f : U n × (ℝ × F.Vᗮ) → ℝ) (x : ℝ × F.Vᗮ) : Prop :=
  ∃ R : U n → ℕ, Measurable R ∧ ∀ᵐ u ∂η, u ∈ A → x ∈ F.domain K L u → 0 < f (u,x) →
    F.Differentiated K L u x ∧
      R u = finrank ℝ (LinearMap.range (F.sample K L u x).toLinearMap)

def Traces (F : Frame n j) (K L : ConvexBody (E n)) (A : Set (U n))
    (η : Measure (U n)) (f : U n × (ℝ × F.Vᗮ) → ℝ) : Prop :=
  ∀ᵐ u ∂η, u ∈ A → (∀ z ∈ F.domain K L u, 0 < f (u,z)) → ∃ C, F.Trace K L u C

def Data (F : Frame n j) (K L : ConvexBody (E n)) (A : Set (U n)) (u : U n)
    (z x y a b : ℝ × F.Vᗮ) : Prop :=
  ∃ D : Set (U n), D ⊆ A ∧ u ∈ D ∧ (F.centered K L u z).Dense D ∧
    Compare D (F.centered K L u z).point (F.centered K L u x).point ∧
    Compare D (F.centered K L u z).point (F.centered K L u y).point ∧
    (∀ v ∈ D, ∃ C, F.Trace K L v C) ∧
    (∀ v ∈ D, F.Seen K L v z) ∧ (∀ v ∈ D, F.Seen K L v x) ∧
    (∀ v ∈ D, F.Seen K L v y) ∧ (∀ v ∈ D, a ∈ F.domain K L v) ∧
    (∀ v ∈ D, b ∈ F.domain K L v) ∧
    (∀ v ∈ D, finrank ℝ (LinearMap.range (F.sample K L v x).toLinearMap) =
      finrank ℝ (LinearMap.range (F.sample K L u x).toLinearMap))

theorem dense_at (h : Site F K L A δ) (hj : 2 ≤ j) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hf : Law F K L A η 0 f) (hm : MeasurableSet D) (hd : D ⊆ A)
    (hz : ∀ u ∈ D, z ∈ F.domain K L u) (hp : ∀ u ∈ D, 0 < f (u,z)) :
    ∀ᵐ u ∂η, u ∈ D → (F.centered K L u z).Dense D := by
  filter_upwards [h.ae_means hj hs hk hf hm hd hz hp] with u hu hD
  refine ⟨?_,⟨u,hD,sub_self _⟩,(hu hD).2⟩
  exact hm.image_of_measurable_injOn ((F.measurable_graphPoint K L z).sub measurable_const)
    (fun v hv w hw he => h.graphPoint_inj hs hk hd hz hv hw (sub_left_inj.mp he))

theorem regular_at (h : Site F K L A δ) (hj : 2 ≤ j) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hf : Law F K L A η 0 f) (hz : AtParameter F K L A η f z) :
    ∀ᵐ u ∂η, u ∈ A → z ∈ F.domain K L u → 0 < f (u,z) →
      F.Seen K L u z ∧ SmallMean (F.sectionBase K L u z) (F.sectionHeight K L u z)
      (fderiv ℝ (F.sectionTilt K L u z)) 0 := by
  obtain ⟨R,hR,he⟩ := hz
  have hm : MeasurableSet {v ∈ A | z ∈ F.domain K L v ∧ 0 < f (v,z)} :=
    h.meas.inter ((F.measurable_domain K L z).inter
      (measurableSet_lt measurable_const (hf.meas.comp (measurable_id.prodMk measurable_const))))
  filter_upwards [he,h.ae_means hj hs hk hf hm (fun _ hv => hv.1)
    (fun _ hv => hv.2.1) (fun _ hv => hv.2.2)] with u hu hu' hA h₁ h₂
  exact ⟨⟨h₁,(hu hA h₁ h₂).1⟩,(hu' ⟨hA,h₁,h₂⟩).1⟩

end Site
end Dar.Boundary.Chart
