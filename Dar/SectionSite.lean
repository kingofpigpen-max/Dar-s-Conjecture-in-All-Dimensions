module

public import Dar.ChartPropagation
public import Dar.SectionBall
public import Dar.SectionDensity

@[expose] public section

/-!
# The section density on a common set of normal directions

The projected section measure is absolutely continuous with respect to
any measure dominating the normal measure of the reference sum.
Interpolation on parameter simplices gives a smooth density.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} {F : Frame n j} {K L Y : ConvexBody (E n)}
  {s t δ : ℝ} {A D : Set (U n)} {η : Measure (U n)}

theorem Frame.measurable_direction (F : Frame n j) : Measurable F.direction := by
  classical
  let S := {u : U n | F.part u.val ≠ 0}
  have hS : MeasurableSet S :=
    ((isClosed_eq (show Continuous fun u : U n => F.part u.val by fun_prop)
      continuous_const).isOpen_compl).measurableSet
  have he : S.piecewise F.direction (fun _ => F.vertical) = F.direction := by
    funext u
    by_cases h : F.part u.val = 0
    · simp [S,h,Frame.direction]
    exact piecewise_eq_of_mem _ _ _ (show u ∈ S from h)
  rw [← he]
  exact F.continuousOn_direction.measurable_piecewise continuousOn_const hS

structure Site (F : Frame n j) (K L : ConvexBody (E n)) (A : Set (U n)) (δ : ℝ) : Prop where
  meas : MeasurableSet A
  pos : 0 < δ
  lower : ∀ u ∈ A, δ ≤ ⟪u.val,F.axis.val⟫
  proj : InjOn F.direction A
  transverse : ∀ u ∈ A, InjOn F.index (exposed (K+L) u)

namespace Site

theorem subset (h : Site F K L A δ) (hd : MeasurableSet D) (hs : D ⊆ A) : Site F K L D δ :=
  ⟨hd,h.pos,fun u hu => h.lower u (hs hu),h.proj.mono hs,fun u hu => h.transverse u (hs hu)⟩

theorem positive (h : Site F K L A δ) : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫ :=
  fun u hu => h.pos.trans_le (h.lower u hu)

theorem image (h : Site F K L A δ) : MeasurableSet (F.direction '' A) :=
  h.meas.image_of_measurable_injOn F.measurable_direction h.proj

variable [NeZero n] [NeZero j]

theorem null (h : Site F K L A δ) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hη : (joint (K+L)).map Prod.fst ≪ η) (ht : 0 ≤ t)
    {z : ℝ × F.Vᗮ} (hz : ∀ u ∈ A, z ∈ F.domain K L u) (ha : η A = 0) :
    areaMeasure (j-1) (F.sectionAt K L z+t • unitBall j) (F.direction '' A) = 0 := by
  obtain h₀ | ⟨u,hu⟩ := A.eq_empty_or_nonempty
  · simp [h₀]
  have hi := (Frame.active_domain hs hk (h.positive u hu) (hz u hu)).1.full
  have h₁ := (Frame.mem_domain.mp (hz u hu)).1
  have h₂ := mul_pos (sub_pos.mpr h₁.2) hs
  have h₃ := blend_parallel hs hk h₁ L
  have h₄ := joint_mono hn hi (blend K L (1-z.1))
  rw [blend_complement _ _ h₁,joint_fst hn hi,← area_map hn hi] at h₄
  have h₅ : surf (blend K L z.1) (patch (blend K L z.1) A) = 0 := by
    have hx := nonpos_iff_eq_zero.mp ((h₄ A).trans_eq (hη ha))
    rw [Measure.map_apply_of_aemeasurable (ae_normal hn hi) h.meas] at hx
    have hr : Regular (blend K L z.1) := h₃.symm ▸ regular_parallel _ h₂
    rw [hr.patch_eq hi]
    exact measure_mono_null inter_subset_right hx
  apply Frame.null_from_dense hj h₂ h₃ h.meas h.positive h.proj
    (fun v hv => Frame.inj_blend (h.transverse v hv) h₁)
    (fun v hv => (Frame.mem_domain.mp (hz v hv)).2)
  have hm := Frame.ball_disintegrate hn hj hi h₂ h₃ ht h.meas MeasurableSet.univ
    h.lower h.pos h.proj
  rw [preimage_univ,inter_univ,Measure.restrict_eq_zero.mpr h₅,lintegral_zero_measure,
    setLIntegral_univ] at hm
  exact (lintegral_eq_zero_iff (F.measurable_ball_mass hj hi h₂ h₃ ht h.meas h.positive h.proj)).mp
    hm.symm

theorem density (h : Site F K L A δ) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (hs : 0 < s) (hk : K = Y+s • unitBall n) [IsFiniteMeasure η]
    (hη : (joint (K+L)).map Prod.fst ≪ η) (ht : 0 ≤ t) :
    ∃ f : U n × (ℝ × F.Vᗮ) → ℝ, Measurable f ∧
      (∀ y (D : Set (U n)), MeasurableSet D → D ⊆ A → (∀ u ∈ D, y ∈ F.domain K L u) →
        areaMeasure (j-1) (F.sectionAt K L y+t • unitBall j) (F.direction '' D) =
          η.withDensity (fun u => ENNReal.ofReal (f (u,y))) D) ∧
      (∀ u y, 0 ≤ f (u,y)) ∧ (∀ u y, y ∉ F.domain K L u → f (u,y) = 0) ∧
      ∀ᵐ u ∂η, ContDiffOn ℝ 2 (fun y => f (u,y)) (F.domain K L u) ∧
        ((∀ y ∈ F.domain K L u, 0 < f (u,y)) ∨ (∀ y ∈ F.domain K L u, f (u,y) = 0)) := by
  apply section_density hj η (F.domain K L) (F.convex_domain K L) (F.open_domain K L)
    (F.measurable_domain K L) F.direction F.measurable_direction A h.meas h.proj
    (F.sectionAt K L) (t • unitBall j)
  · intro y D hD hsub hd hz
    exact (h.subset hD hsub).null hn hj hs hk hη ht hd hz
  · intro m y hy D hD hsub hc
    have h' := h.subset hD hsub
    exact Frame.area_cells hj hs hk hD h'.positive h'.proj h'.transverse hy hc _

end Site
end Dar.Boundary.Chart
