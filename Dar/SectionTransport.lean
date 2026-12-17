module

public import Dar.SectionFirstMoment
public import Dar.FullMeasureLimit

@[expose] public section

/-!
# Passing to the matched coordinates

The determinant of the normalization occurs on both sides of the
volume comparison. Hence the change of variables is uniform even
when the sections become arbitrarily eccentric.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

namespace Dar.Sections

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D D' : Set X} {f g : X → ℝ} {G G' : X → X}
  {E : Submodule ℝ X} {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X}
  {α C c : ℝ}

variable [MeasurableSpace X] [BorelSpace X]

theorem Scale.full_image (s : Scale l E D f G h L α C) {T K : Set X}
    (ht : MeasurableSet T) (hz : 0 ∈ T) (hm : SmallMean D f (T.indicator fun _ => (1:ℝ)) 0)
    (hk : IsCompact K) (ho : K ⊆ strip E α) :
    ∀ᶠ z in full l (volume.restrict K), L z.1 z.2 ∈ T := by
  rw [full_iff]
  apply (s.first_moment hm hk ho).congr
  intro i
  let A := (L i ⁻¹' T)ᶜ
  have ha : MeasurableSet A := (ht.preimage (L i).continuous.measurable).compl
  have he : (fun x => ‖T.indicator (fun _ => (1:ℝ)) (L i x) -
      T.indicator (fun _ => (1:ℝ)) 0‖ₑ) = A.indicator (fun _ => (1:ℝ≥0∞)) := by
    ext x
    by_cases hx : L i x ∈ T <;> simp [A,hx,hz,Set.indicator]
  rw [he,lintegral_indicator ha,lintegral_const,Measure.restrict_apply_univ,one_mul]
  rfl

variable {Y : Type*} [Nonempty Y] {B : Set Y} {z w : Y → X}

noncomputable def matched (B : Set Y) (z w : Y → X) (M : X ≃L[ℝ] X) (x : X) :=
  M.symm (w (Function.invFunOn z B (M x)))

def Compare (B : Set Y) (z w : Y → X) :=
  ∃ a : ℝ≥0∞, a ≠ ⊤ ∧ ∀ S ⊆ B, volume (z '' S) ≤ a * volume (w '' S)

theorem Compare.transfer (hv : Compare B z w) {K J : Set X} (hk : MeasurableSet K)
    (ht : ∀ᶠ v in full l (volume.restrict J), L v.1 v.2 ∈ z '' B)
    (hm : ∀ᶠ i in l, ∀ b ∈ B, (L i).symm (z b) ∈ J → (L i).symm (w b) ∈ K)
    (hj : MeasurableSet J) :
    Tendsto (fun v => (v.1,matched B z w (L v.1) v.2))
      (full l (volume.restrict J)) (full l (volume.restrict K)) := by
  obtain ⟨a,ha,hv⟩ := hv
  let A := fun i => {x | L i x ∈ z '' B ∧ matched B z w (L i) x ∈ K}
  have ha' : ∀ᶠ v in full l (volume.restrict J), v.2 ∈ A v.1 := by
    have hx : ∀ᶠ v in full l (volume.restrict J), v.2 ∈ J := by
      rw [full_iff]
      simp only [Measure.restrict_apply' hj]
      simp [show {x | x ∉ J} ∩ J = ∅ by ext; simp,tendsto_const_nhds]
    filter_upwards [ht,hx,(full_fst l (volume.restrict J)).eventually hm] with v hv hx hi
    exact ⟨hv,hi _ (Function.invFunOn_mem hv) (by rwa [Function.invFunOn_eq hv,
      ContinuousLinearEquiv.symm_apply_apply])⟩
  apply full_transfer (fun i => matched B z w (L i)) ha ha'
  intro i S
  rw [Measure.restrict_apply' hk]
  apply (Measure.restrict_le_self _).trans
  let T := {b ∈ B | w b ∈ L i '' (S ∩ K)}
  let d := ENNReal.ofReal |LinearMap.det (L i : X →ₗ[ℝ] X)|
  have hd : d ≠ 0 := by
    simpa only [d,LinearEquiv.coe_det] using
      (ENNReal.ofReal_pos.mpr (abs_pos.mpr (LinearEquiv.det (L i).toLinearEquiv).ne_zero)).ne'
  apply (ENNReal.mul_le_mul_iff_right hd ENNReal.ofReal_ne_top).mp
  rw [mul_left_comm d a]
  have hsub : L i '' (A i ∩ (matched B z w (L i)) ⁻¹' S) ⊆ z '' T := by
    rintro _ ⟨x,⟨⟨hx,hk'⟩,hs⟩,rfl⟩
    refine ⟨_,⟨Function.invFunOn_mem hx,?_⟩,Function.invFunOn_eq hx⟩
    exact ⟨_,⟨hs,hk'⟩, (L i).apply_symm_apply _⟩
  have he := (measure_mono (μ := volume) hsub).trans ((hv T fun _ hb => hb.1).trans
    (mul_le_mul_right (measure_mono (show w '' T ⊆ L i '' (S ∩ K) from
      by rintro _ ⟨b,hb,rfl⟩; exact hb.2)) _))
  rw [Measure.addHaar_image_continuousLinearEquiv,
    Measure.addHaar_image_continuousLinearEquiv] at he
  exact he

end Dar.Sections
