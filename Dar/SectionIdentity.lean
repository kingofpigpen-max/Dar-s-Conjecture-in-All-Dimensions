module

public import Dar.SectionInverse

@[expose] public section

/-!
# Identification of the local Jacobian

The derivative is taken at the actual boundary point. Only the
unperturbed surface measure is needed to obtain differentiability.
Comparing the two expressions for the marked measure then identifies
the determinant for each fixed perturbation.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} {F : Frame n j} {K L M Y : ConvexBody (E n)}
  {s t δ a : ℝ} {A : Set (U n)} {η : Measure (U n)}
  {f g : U n × (ℝ × F.Vᗮ) → ℝ}

def Good (M Y : ConvexBody (E n)) (u : U n) (x : E n) : Prop :=
  x ∈ intrinsicInterior ℝ (exposed M u) ∧ DifferentiableAt ℝ (gauss Y) x

theorem measurable_good (M Y : ConvexBody (E n)) :
    MeasurableSet {z : U n × E n | Good M Y z.1 z.2} :=
  (measurable_intrinsic_exposed M).inter ((measurableSet_of_differentiableAt ℝ (gauss Y)).preimage
    measurable_snd)

theorem Good.positive {u : U n} {x : E n} (hg : Good M Y u x)
    (hs : 0 < s) (hk : M = Y+s • unitBall n) :
    (shape Y x).IsPositive := by
  have hx : (u,x) ∈ bundle M := show x ∈ exposed M u from intrinsicInterior_subset hg.1
  rw [hk] at hx
  exact shape_positive (by rwa [coreDist_eq hs.le hx]) hg.2

variable [NeZero n] [NeZero j] [IsFiniteMeasure η]

namespace Site

theorem regular_ae (h : Site F K L A δ) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : (interior (M : Set (E n))).Nonempty)
    (hs : 0 < s) (hk : M = Y+s • unitBall n) (he : M = blend K L a)
    (hfull : ∀ u ∈ A, (interior (F.foot M u)).Nonempty)
    (hf : Law F K L A η 0 f) :
    ∀ᵐ u ∂η, u ∈ A → ∀ᵐ q : F.Vᗮ,
      (a,q) ∈ F.domain K L u → 0 < f (u,a,q) → Good M Y u (F.locate M (u,q)) := by
  have h₁ : ∀ u ∈ A, InjOn F.index (exposed M u) := by
    intro u hu
    rw [he]
    exact Frame.inj_blend (h.transverse u hu) ha
  have h₂ : ∀ᵐ p ∂F.marked M Y A 0, Good M Y p.1 (F.locate M p) := by
    apply (ae_map_iff F.measurable_mark.aemeasurable
      ((measurable_good M Y).preimage (F.measurable_unmark M))).mpr
    apply (withDensity_absolutelyContinuous _ _).ae_le
    have hd : ∀ᵐ z ∂joint M, DifferentiableAt ℝ (gauss Y) z.2 := by
      rw [hk] at hi ⊢
      exact gauss_ae_joint hn hs hi
    filter_upwards [Frame.unmark_ae hn hi hs hk h.meas h₁,
      ae_restrict_of_ae (intrinsic_exposed_ae_joint hn hi hs hk),ae_restrict_of_ae hd] with z hz hi' hd'
    change F.unmark M (F.mark z) ∈ {w : U n × E n | Good M Y w.1 w.2}
    rw [hz]
    exact ⟨hi',hd'⟩
  rw [h.marked_eq hn hj ha hi hs hk he hfull le_rfl hf,
    ae_withDensity_iff (Frame.measurable_weight hf.meas _),
    ae_restrict_iff' (F.measurable_zone K L h.meas _)] at h₂
  filter_upwards [Measure.ae_ae_of_ae_prod h₂] with u hu hA
  filter_upwards [hu] with q hq hz hp
  exact hq ⟨hA,hz⟩ (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (F.direction_pos (h.positive u hA)).2).ne'
    (ENNReal.ofReal_pos.mpr hp).ne')

theorem determinant_ae (h : Site F K L A δ) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : (interior (M : Set (E n))).Nonempty)
    (hs : 0 < s) (hk : M = Y+s • unitBall n) (he : M = blend K L a)
    (hfull : ∀ u ∈ A, (interior (F.foot M u)).Nonempty)
    (hf : Law F K L A η 0 f) (ht : 0 ≤ t) (hg : Law F K L A η t g) :
    ∀ᵐ u ∂η, u ∈ A → ∀ᵐ q : F.Vᗮ, (a,q) ∈ F.domain K L u →
      0 < f (u,a,q) → g (u,a,q) = f (u,a,q) * F.determinant Y t (F.unmark M (u,q)) := by
  have h₁ : ∀ u ∈ A, InjOn F.index (exposed M u) := by
    intro u hu
    rw [he]
    exact Frame.inj_blend (h.transverse u hu) ha
  let μ := (η.prod volume).restrict (F.zone K L A a)
  let d := fun p => ENNReal.ofReal (F.determinant Y t (F.unmark M p))
  have hd : Measurable d := ((F.measurable_determinant Y t).comp
    (F.measurable_unmark M)).ennreal_ofReal
  have hw : Measurable (F.weight f a) := Frame.measurable_weight hf.meas _
  have hw' : Measurable (F.weight g a) := Frame.measurable_weight hg.meas _
  have h₂ := Frame.marked_density hn hi hs hk h.meas h₁ t
  rw [h.marked_eq hn hj ha hi hs hk he hfull ht hg,
    h.marked_eq hn hj ha hi hs hk he hfull le_rfl hf,← withDensity_mul _ hw hd] at h₂
  have h₃ : F.weight g a =ᵐ[μ] F.weight f a * d := by
    have heq := μ.rnDeriv_withDensity hw'
    rw [show μ.withDensity (F.weight g a) = μ.withDensity (F.weight f a * d) from h₂] at heq
    exact heq.symm.trans (μ.rnDeriv_withDensity (hw.mul hd))
  have h₄ := (ae_restrict_iff' (F.measurable_zone K L h.meas a)).mp h₃
  filter_upwards [Measure.ae_ae_of_ae_prod h₄,h.regular_ae hn hj ha hi hs hk he hfull hf]
    with u hu hgood hA
  filter_upwards [hu,hgood hA] with q hq hq' hz hp
  have hdet : 0 < F.determinant Y t (F.unmark M (u,q)) :=
    Wedge.positive_det (F.sectionShape_pos u ((hq' hz hp).positive hs hk)).toLinearMap ht
  have hpos := (F.direction_pos (h.positive u hA)).2
  have hh := congrArg ENNReal.toReal (hq ⟨hA,hz⟩)
  simp only [Frame.weight,Pi.mul_apply,d,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hpos.le,ENNReal.toReal_ofReal hdet.le,
    ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal (hg.nonneg _ _),mul_assoc] at hh
  exact mul_left_cancel₀ hpos.ne' hh

end Site
end Dar.Boundary.Chart
