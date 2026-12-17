module

public import Dar.IntersectionTransfer
public import Dar.CurvatureIntegrable

@[expose] public section

/-!
# Differentiability of the transferred normal on prescribed levels
-/

open MeasureTheory Set ConvexBody Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Intersection
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β : ℝ} {x y z o : E n} {u v : U n}

theorem transfer_dilate (C Y : ConvexBody (E n)) (t : ℝ) (hr : 0 < r) :
    transfer C Y t ∘ normalDilate C r = transfer C Y t := by
  ext x : 1
  have he : nearest C (normalDilate C r x) = nearest C x := by
    apply nearest_eq_of_support (nearest_mem C x)
    intro z hz
    rw [normalDilate,add_sub_cancel_left,real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (nearest_support C x z hz)
  simp only [Function.comp_apply,transfer,he]

theorem transfer_ray {a : ℝ} (hu : (u,x) ∈ bundle C) (ha : 0 < a) (hr : 0 < r)
    (hg : DifferentiableAt ℝ (gauss C) (x+a • u.val))
    (hf : DifferentiableAt ℝ (transfer C Y t) (x+a • u.val)) :
    DifferentiableAt ℝ (transfer C Y t) (x+r • u.val) := by
  let z := x+r • u.val
  have hd := (differentiable_gauss_ray hu ha hr).mp hg
  have hs : 0 < coreDist C z := by unfold z; rw [coreDist_ray hu hr.le]; exact hr
  have hn : DifferentiableAt ℝ (nearest C) z := by
    have he : nearest C = fun y => y - coreDist C y • gauss C y := by
      ext y : 1
      exact (eq_sub_iff_add_eq.mpr (gauss_decomp C y))
    rw [he]
    exact (differentiableAt_id (𝕜:=ℝ)).sub ((coreDist_hasGradientAt hs).differentiableAt.smul hd)
  have ht : DifferentiableAt ℝ (normalDilate C (a/r)) z :=
    hn.add ((differentiableAt_id.sub hn).const_smul (a/r))
  have hf' : DifferentiableAt ℝ (transfer C Y t) (normalDilate C (a/r) z) := by
    unfold z
    rwa [normalDilate_ray hu hr.le,div_mul_cancel₀ _ hr.ne']
  have hh := hf'.comp z ht
  rwa [transfer_dilate _ _ _ (div_pos ha hr)] at hh

theorem transfer_ae_surf [NeZero n] (hn : 2 ≤ n) (hr : 0 < r)
    (hi : (interior (↑(C+r • unitBall n) : Set (E n))).Nonempty) (Y : ConvexBody (E n)) (t : ℝ) :
    ∀ᵐ z ∂surf (C+r • unitBall n), DifferentiableAt ℝ (transfer C Y t) z := by
  obtain ⟨M,hl⟩ := transfer_lip C Y t
  have hh := (measurableSet_of_differentiableAt ℝ (gauss C)).inter
    (measurableSet_of_differentiableAt ℝ (transfer C Y t))
  have hv : ∀ᵐ z ∂volume, z ∉ C → DifferentiableAt ℝ (gauss C) z ∧
      DifferentiableAt ℝ (transfer C Y t) z := by
    filter_upwards [gauss_ae_volume C,hl.ae_differentiableAt (μ:=volume)] with z hz hz' he
    exact ⟨hz he,hz'⟩
  have h := ray_transfer hn hr hi hh hv (fun u x hx a ha hd =>
    ⟨(differentiable_gauss_ray hx ha hr).mp hd.1,transfer_ray hx ha hr hd.1 hd.2⟩)
  exact h.mono fun _ h => h.2

theorem transfer_ae_joint [NeZero n] (hn : 2 ≤ n) (hr : 0 < r)
    (hi : (interior (↑(C+r • unitBall n) : Set (E n))).Nonempty) (Y : ConvexBody (E n)) (t : ℝ) :
    ∀ᵐ z ∂joint (C+r • unitBall n), DifferentiableAt ℝ (transfer C Y t) z.2 := by
  rw [joint]
  exact (ae_map_iff (ae_pair hn hi)
    (measurable_snd (measurableSet_of_differentiableAt ℝ (transfer C Y t)))).mpr
      (transfer_ae_surf hn hr hi Y t)

end Dar.Boundary.Intersection
