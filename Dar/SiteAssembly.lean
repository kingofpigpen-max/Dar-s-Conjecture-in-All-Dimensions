module

public import Dar.SectionRepresentation
public import Dar.MidpointInput
public import Dar.LocalCharts

@[expose] public section

/-!
# The three curvature forms in a common chart

The normal Jacobian is constant in the section variables. Absorbing it
in the density preserves joint log concavity. The geometric factor map
depends only on the common exposed directions of the two generators.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} {F : Frame n j} {K L : ConvexBody (E n)} {u : U n}
  {f : U n × (ℝ × F.Vᗮ) → ℝ} {B : ℝ × F.Vᗮ → E j →L[ℝ] E j}

private theorem scalar_concave (hu : F.part u.val ≠ 0)
    (hb : Transverse.Joint (F.domain K L u) B)
    (hp : ∀ z ∈ F.domain K L u, 0 < f (u,z)) {t : ℝ} (ht : 0 ≤ t)
    (h : ConcaveOn ℝ (F.domain K L u)
      (fun z => Real.log (f (u,z) * LinearMap.det (1 + t • (B z).toLinearMap)))) :
    ConcaveOn ℝ (F.domain K L u)
      (fun z => Real.log (F.scalar f u z * LinearMap.det (1 + t • (B z).toLinearMap))) := by
  apply ((concaveOn_const (Real.log ‖F.part u.val‖⁻¹) hb.convex).add h).congr
  intro z hz
  have hd := Wedge.positive_det (hb.positive z hz).toLinearMap ht
  simp only [Pi.add_apply,Frame.scalar,mul_assoc]
  exact (Real.log_mul (inv_pos.mpr (norm_pos_iff.mpr hu)).ne' (mul_pos (hp z hz) hd).ne').symm

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 900000 in
theorem MidpointInput.localCharts [NeZero n] (h : MidpointInput n) (w : ℝ) :
    LocalCharts n w := by
  intro j _ hn hj hw F K L Y Z s t x y δ A hsite hfull hs hk ht hl hx hxy hy
    η _ hη k r _ _ _ I J H p q d X V D hp hi hq hj' hd hh hxD hyD hzD
  obtain ⟨f,hf⟩ := hsite.law hn hj hs hk hη (t := 0) le_rfl
  have hm := h hn hj hsite hfull hs hk ht hl hη hf
  have he := hsite.extend hn hj hs hk hη hfull hf
  have ha : x ∈ Ioo (0:ℝ) 1 := ⟨hx,hxy.trans hy⟩
  have hb : y ∈ Ioo (0:ℝ) 1 := ⟨hx.trans hxy,hy⟩
  have hc : (1-w)*x+w*y ∈ Ioo (0:ℝ) 1 :=
    convex_Ioo _ _ ha hb (sub_nonneg.mpr hw.2.le) hw.1.le (sub_add_cancel _ _)
  filter_upwards [hf.reg,he,hm,hsite.represents hn hj ha hp hi hfull hf hxD,
    hsite.represents hn hj hb hq hj' hfull hf hyD,
    hsite.represents hn hj hc hd hh hfull hf hzD] with u hu he' hm' rx ry rz huA
  specialize rx huA
  specialize ry huA
  specialize rz huA
  obtain ⟨hsmooth,hpos | hzero⟩ := hu
  case inr =>
    left
    intro v
    rw [rx.1 hzero,ry.1 hzero,rz.1 hzero]
    simp
  obtain ⟨B,hB,hagree,hlog⟩ := he' huA hpos
  obtain ⟨T,hsurj,hT⟩ := Frame.fixed_factor (hsite.transverse u huA)
    (hfull u huA) (hsite.positive u huA)
  have hu := (F.direction_pos (hsite.positive u huA)).1
  have hleft := Frame.domain_range (hfull u huA) ha
  obtain ⟨o,ho,_⟩ := hleft
  let S : Transverse.Sheet (E n) ℝ F.Vᗮ (E j) :=
    { O := F.domain K L u
      A := B
      f := F.scalar f u
      T := T
      x := x
      y := y
      o := o
      joint := hB
      compact := F.compact_domain K L u
      smooth := contDiffOn_const.mul hsmooth
      pos := fun z hz => mul_pos (inv_pos.mpr (norm_pos_iff.mpr hu)) (hpos z hz)
      concave := fun t ht => scalar_concave hu hB hpos ht (hlog t ht)
      surj := hsurj
      left := Frame.domain_range (hfull u huA) ha
      right := Frame.domain_range (hfull u huA) hb
      base := ho }
  refine Or.inr ⟨j,F.Vᗮ,S,hm' huA hpos B hB hagree o ho,?_,?_,?_⟩
  · intro v
    rw [smul_apply,real_inner_smul_left,rx.2 T B hT hagree]
    rfl
  · intro v
    rw [smul_apply,real_inner_smul_left,ry.2 T B hT hagree]
    rfl
  exact rz.2 T B hT hagree

end Dar.Boundary.Chart
