module

public import Dar.SectionSite
public import Dar.ChartLog
public import Dar.ChartConcave

@[expose] public section

/-!
# Log concavity of section densities

The two weighted endpoint sections may replace the intermediate
section on their common admissible directions. Applying the density
inequality in the section plane and passing from a dense family to
all parameters gives log concavity.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} {F : Frame n j} {K L Y : ConvexBody (E n)}
  {s t δ a b : ℝ} {A : Set (U n)} {η : Measure (U n)} {y z : ℝ × F.Vᗮ}

theorem blend_combo (K L : ConvexBody (E n)) {p q : ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) :
    blend K L (a*p+b*q) = a • blend K L p + b • blend K L q := by
  have ht : a*p+b*q ∈ Ioo (0:ℝ) 1 := convex_Ioo _ _ hp hq ha.le hb.le hab
  apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
  intro u
  rw [innerSupportFun_add,innerSupportFun_smul ha.le,innerSupportFun_smul hb.le]
  change h _ u = a * h _ u + b * h _ u
  rw [blend_support _ _ hp,blend_support _ _ hq,blend_support _ _ ht]
  linear_combination -h K u * hab

namespace Site

variable [NeZero j]

theorem combo (h : Site F K L A δ) (hj : 2 ≤ j)
    (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hy : ∀ u ∈ A, y ∈ F.domain K L u) (hz : ∀ u ∈ A, z ∈ F.domain K L u)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) (Z : ConvexBody (E j)) :
    areaMeasure (j-1) (F.sectionAt K L (a • y+b • z) + Z) (F.direction '' A) =
    areaMeasure (j-1) (a • (F.sectionAt K L y+Z) + b • (F.sectionAt K L z+Z))
      (F.direction '' A) := by
  obtain h₀ | ⟨u,hu⟩ := A.eq_empty_or_nonempty
  · simp [h₀]
  have hx := fun v hv => Frame.active_domain hs hk (h.positive v hv) (hy v hv)
  have hw := fun v hv => Frame.active_domain hs hk (h.positive v hv) (hz v hv)
  have h₁ := (Frame.mem_domain.mp (hy u hu)).1
  have h₂ := (Frame.mem_domain.mp (hz u hu)).1
  have ht : a*y.1 + b*z.1 ∈ Ioo (0:ℝ) 1 := convex_Ioo _ _ h₁ h₂ ha.le hb.le hab
  have hg := (hx u hu).1.weighted_area (hw u hu).1 hj ha hb h.image (by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨v,rfl,(hx v hv).2,(hw v hv).2,?_⟩
    rw [← blend_combo _ _ h₁ h₂ ha hb hab]
    exact Frame.inj_blend (h.transverse v hv) ht) Z
  rw [← blend_combo _ _ h₁ h₂ ha hb hab,split_add ha hb hab] at hg
  simpa only [Frame.sectionAt,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,Measure.restrict_apply_univ] using congrArg (fun μ => μ univ) hg

omit [NeZero j] in
structure Law (F : Frame n j) (K L : ConvexBody (E n)) (A : Set (U n))
    (η : Measure (U n)) (t : ℝ) (f : U n × (ℝ × F.Vᗮ) → ℝ) : Prop where
  meas : Measurable f
  rep : ∀ y (D : Set (U n)), MeasurableSet D → D ⊆ A → (∀ u ∈ D, y ∈ F.domain K L u) →
    areaMeasure (j-1) (F.sectionAt K L y+t • unitBall j) (F.direction '' D) =
      η.withDensity (fun u => ENNReal.ofReal (f (u,y))) D
  nonneg : ∀ u y, 0 ≤ f (u,y)
  off : ∀ u y, y ∉ F.domain K L u → f (u,y) = 0
  reg : ∀ᵐ u ∂η, ContDiffOn ℝ 2 (fun y => f (u,y)) (F.domain K L u) ∧
    ((∀ y ∈ F.domain K L u, 0 < f (u,y)) ∨ (∀ y ∈ F.domain K L u, f (u,y) = 0))

variable {f : U n × (ℝ × F.Vᗮ) → ℝ} [IsFiniteMeasure η]

theorem law [NeZero n] (h : Site F K L A δ) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hη : (joint (K+L)).map Prod.fst ≪ η) (ht : 0 ≤ t) :
    ∃ f, Law F K L A η t f := by
  obtain ⟨f,hf,hr,hn,ho,hg⟩ := h.density hn hj hs hk hη ht
  exact ⟨f,hf,hr,hn,ho,hg⟩

theorem log_concave (h : Site F K L A δ) (hj : 2 ≤ j)
    (hs : 0 < s) (hk : K = Y+s • unitBall n) (hf : Law F K L A η t f) :
    ∀ᵐ u ∂η, u ∈ A → ConcaveOn ℝ (F.domain K L u) (fun y => Real.log (f (u,y))) := by
  rw [← ae_restrict_iff' h.meas]
  apply ae_log_concave (F.convex_domain K L) (F.open_domain K L) (ae_restrict_of_ae hf.reg)
  intro y z a b ha hb hab
  let B := (A ∩ {u | y ∈ F.domain K L u}) ∩ {u | z ∈ F.domain K L u}
  have hBA : B ⊆ A := fun _ hu => hu.1.1
  have hB : MeasurableSet B := (h.meas.inter (F.measurable_domain K L y)).inter
    (F.measurable_domain K L z)
  rw [ae_restrict_iff' h.meas]
  obtain h₀ | ⟨u,hu⟩ := B.eq_empty_or_nonempty
  · filter_upwards with u hu hy hz
    exact False.elim (h₀.subset (show u ∈ B from ⟨⟨hu,hy⟩,hz⟩))
  let C := fun x => F.sectionAt K L x + t • unitBall j
  have h₁ : (interior (↑(C y) : Set (E j))).Nonempty :=
    Ellipsoid.full_add (Frame.active_domain hs hk (h.positive u (hBA hu)) hu.1.2).1.body_full _
  have h₂ : (interior (↑(C z) : Set (E j))).Nonempty :=
    Ellipsoid.full_add (Frame.active_domain hs hk (h.positive u (hBA hu)) hu.2).1.body_full _
  have hm (x) : Measurable (fun u => f (u,x)) := hf.meas.comp (measurable_id.prodMk measurable_const)
  have h₃ : ChartRep η F.direction B (areaMeasure (j-1) (a • C y + b • C z))
      (fun u => f (u,a • y + b • z)) := by
    intro D hD hDB
    have hDA := hDB.trans hBA
    rw [← (h.subset hD hDA).combo hj hs hk (y := y) (z := z)
      (fun _ hv => (hDB hv).1.2) (fun _ hv => (hDB hv).2) ha hb hab (t • unitBall j)]
    exact hf.rep _ D hD hDA fun v hv =>
      F.convex_domain K L v (hDB hv).1.2 (hDB hv).2 ha.le hb.le hab
  have h₄ := chart_concave hj hB F.direction F.measurable_direction (h.proj.mono hBA)
    h₁ h₂ ha hb hab (hm y) (hm z) (hm (a • y+b • z)) (fun u => hf.nonneg u _)
    (fun u => hf.nonneg u _) (fun u => hf.nonneg u _)
    (fun D hD hDB => hf.rep _ D hD (hDB.trans hBA) (fun _ hv => (hDB hv).1.2))
    (fun D hD hDB => hf.rep _ D hD (hDB.trans hBA) (fun _ hv => (hDB hv).2)) h₃
  filter_upwards [h₄] with v hv hA hy hz
  exact hv ⟨⟨hA,hy⟩,hz⟩

end Site
end Dar.Boundary.Chart
