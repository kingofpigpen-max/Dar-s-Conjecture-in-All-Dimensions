module

public import Dar.GraphInverse
public import Dar.GraphProfile
public import Dar.SectionSubdivision

@[expose] public section

/-!
# Positive ranges at a fixed normal

A transverse matrix is needed only on its range. This range is the
same throughout the open parameter domain. A single differentiated
sample places the whole range in the tangent hyperplane.
-/

open Set ConvexBody Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary.Chart
open Competitor Sections

variable {n j : ℕ} [NeZero j] {F : Frame n j} {K L Y : ConvexBody (E n)}
  {s : ℝ} {u v : U n} {x y z o : ℝ × F.Vᗮ}
  {B : ℝ × F.Vᗮ → E j →L[ℝ] E j}

namespace Frame

noncomputable def centered (F : Frame n j) (K L : ConvexBody (E n)) (u : U n)
    (x : ℝ × F.Vᗮ) : Contact (base F.vertical) (U n) :=
  ⟨F.sectionBase K L u x,F.sectionHeight K L u x,F.sectionTilt K L u x,
    fun v => F.graphPoint K L v x - F.graphPoint K L u x⟩

def Seen (F : Frame n j) (K L : ConvexBody (E n)) (u : U n) (x : ℝ × F.Vᗮ) :=
  x ∈ F.domain K L u ∧ F.Differentiated K L u x

structure Trace (F : Frame n j) (K L : ConvexBody (E n)) (u : U n)
    (B : ℝ × F.Vᗮ → E j →L[ℝ] E j) : Prop where
  inj : InjOn F.index (exposed (K+L) u)
  pos : 0 < ⟪u.val,F.axis.val⟫
  joint : Transverse.Joint (F.domain K L u) B
  eq : EqOn B (F.sample K L u) (F.domain K L u ∩ {z | F.Differentiated K L u z})

namespace Trace
variable (h : F.Trace K L u B)
include h

omit [NeZero j] in
theorem tangent (ho : o ∈ F.domain K L u) (hx : F.Seen K L u x) :
    ∀ a ∈ LinearMap.range (B o).toLinearMap, ⟪(F.direction u).val,a⟫ = 0 := by
  rw [h.joint.range_eq ho hx.1]
  rintro _ ⟨b,rfl⟩
  change ⟪(F.direction u).val,B x b⟫ = 0
  refine ((h.joint.positive _ hx.1).isSymmetric (F.direction u).val b).symm.trans ?_
  change ⟪B x (F.direction u).val,b⟫ = 0
  rw [h.eq (x:=x) hx,sample,sectionShape_zero,inner_zero_left]

theorem block (W : Submodule ℝ (E j)) (hx : F.Seen K L u x) :
    (F.centered K L u x).block (plane F.vertical W) =
    row (plane F.vertical W) (congruence F.vertical (F.direction u) (B x)) := by
  change row _ (fderiv ℝ (F.sectionTilt K L u x) 0) = _
  rw [(deriv_sectionTilt h.inj h.pos hx.1 hx.2).fderiv,h.eq (x:=x) hx]

theorem positive (ho : o ∈ F.domain K L u) (hx : F.Seen K L u x) :
    Prekopa.Definite ((F.centered K L u x).block (plane F.vertical
      (LinearMap.range (B o).toLinearMap))) := by
  rw [h.block _ hx]
  have hp := (F.direction_pos h.pos).2
  exact (related_block B x hp (h.tangent ho hx)).definite (inv_pos.mpr hp)
    (h.joint.restrict_definite ho hx.1)

theorem regular (ho : o ∈ F.domain K L u) (hx : F.Seen K L u x)
    (hm : SmallMean (F.sectionBase K L u x) (F.sectionHeight K L u x)
      (fderiv ℝ (F.sectionTilt K L u x)) 0) :
    (F.centered K L u x).Regular (plane F.vertical (LinearMap.range (B o).toLinearMap)) :=
  ⟨profile h.inj h.pos hx.1 hx.2, hm, (h.positive ho hx).isUnit⟩

theorem positive_on (ho : o ∈ F.domain K L u) (hx : F.Seen K L u x) :
    ∀ a ∈ plane F.vertical (LinearMap.range (B o).toLinearMap), a ≠ 0 →
    0 < ⟪fderiv ℝ (F.centered K L u x).gradient 0 a,a⟫ := by
  intro a ha ha'
  let w : plane F.vertical (LinearMap.range (B o).toLinearMap) := ⟨a,ha⟩
  have hp := h.positive ho hx w (fun he => ha' (congrArg Subtype.val he))
  simp only [Contact.block,row,ContinuousLinearMap.comp_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at hp
  exact hp

theorem inverse (ho : o ∈ F.domain K L u) (hx : F.Seen K L u x)
    (hy : F.Seen K L u y) (hz : F.Seen K L u z)
    (hm : let P := plane F.vertical (LinearMap.range (B o).toLinearMap)
          ((F.centered K L u x).block P).inverse =
            midpoint ℝ ((F.centered K L u y).block P).inverse
              ((F.centered K L u z).block P).inverse) :
    let W := LinearMap.range (B o).toLinearMap
    Transverse.radius W B x = midpoint ℝ (Transverse.radius W B y) (Transverse.radius W B z) := by
  dsimp only at hm
  rw [h.block _ hx,h.block _ hy,h.block _ hz] at hm
  have hp := (F.direction_pos h.pos).2
  have ht := h.tangent ho hx
  exact (related_block B x hp ht).midpoint (related_block B y hp ht) (related_block B z hp ht)
    (inv_pos.mpr hp) (h.joint.restrict_definite ho hx.1) (h.joint.restrict_definite ho hy.1)
      (h.joint.restrict_definite ho hz.1) hm

end Trace
end Frame
end Dar.Boundary.Chart
