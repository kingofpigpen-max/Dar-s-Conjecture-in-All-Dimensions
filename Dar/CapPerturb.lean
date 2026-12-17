module

public import Dar.CapTest
public import Dar.CapFrame

@[expose] public section

/-!
# Perturbations in a normalized frame

For a test body H in the new coordinates, the only coefficient
needed in the estimate is an upper bound on the radius of the
projection of its inverse image to the original contact span.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Cut
open Competitor Dar.Dual

variable {n : ℕ} {K L C H : ConvexBody (E n)} {P : Bodies n} {w : ℝ}
variable {μ ν : Measure (U n)} {u : U n} {p : Ioo (0 : ℝ) 1}
variable {pos : Position P K L C} {S : Submodule ℝ (E n)} {b ε D t : ℝ}

private theorem frame_plus (e : E n ≃L[ℝ] E n) (a : E n) (X H : ConvexBody (E n)) :
    frame e a X + H = frame e a (X + H.map e.symm.toContinuousLinearMap) := by
  apply ConvexBody.ext
  rw [coe_add,frame_set,frame_set,coe_add,coe_map,Set.image_add]
  have he : e '' (e.symm.toContinuousLinearMap '' (H : Set (E n))) = (H : Set (E n)) :=
    e.image_symm_image _
  rw [he]
  change ((a + ·) '' (e '' (X : Set (E n)))) + (H : Set (E n)) =
    (a + ·) '' (e '' (X : Set (E n)) + (H : Set (E n)))
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,z,hz,rfl⟩
    exact ⟨y+z,add_mem_add hy hz,(add_assoc _ _ _).symm⟩
  · rintro ⟨_,⟨y,hy,z,hz,rfl⟩,rfl⟩
    exact ⟨a+y,⟨y,hy,rfl⟩,z,hz,add_assoc _ _ _⟩

theorem frame_perturb (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (hc : Contacts K L C μ ν)
    (hs : ∀ v ∈ μ.support, v.val ∈ S)
    (A : CutPiece pos u p) (B : CutPiece pos (-u) (other p))
    (hε : 0 ≤ ε) (he : SmallError μ A B ε) (hD : 0 ≤ D) (hq : mass μ A ≤ D*p.val)
    (e : E n ≃L[ℝ] E n) (a z : E n)
    (hv : ∀ X : Set (E n), volume.real (e '' X) = volume.real X / p.val)
    (hb : 0 ≤ b) (hH : ∀ x ∈ H, ‖S.starProjection (e.symm x)‖ ≤ b) (ht : 0 ≤ t) :
    volume.real ((↑(frame e a A.X + t • H) : Set (E n)) ∩
      (z +ᵥ (frame e a (A.z +ᵥ A.Y) : Set (E n)))) ≤
    (capSupport μ ν A / p.val + (ε + 2*(t*b)*D) / (n:ℝ))^n := by
  let U' := (t • H).map e.symm.toContinuousLinearMap
  have ht' : ∀ x ∈ U', ‖S.starProjection x‖ ≤ t*b := by
    intro x hx
    change x ∈ (↑((t • H).map e.symm.toContinuousLinearMap) : Set (E n)) at hx
    rw [coe_map,coe_smul] at hx
    obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hx
    change ‖S.starProjection (e.symm (t • y))‖ ≤ _
    rw [map_smul,map_smul,norm_smul,Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hH _ hy) ht
  rw [frame_plus,frame_set,frame_set,vadd_comm z a,← vadd_set_inter,Measure.real,measure_vadd]
  have hz : z +ᵥ (e '' (↑(A.z +ᵥ A.Y) : Set (E n))) =
      e '' ((e.symm z + A.z) +ᵥ (A.Y : Set (E n))) := by
    rw [coe_vadd,image_vadd_distrib,← add_vadd,image_vadd_distrib,map_add,e.apply_symm_apply]
  rw [hz,← image_inter e.injective,← Measure.real,hv]
  let Z := (↑(A.X+U') : Set (E n)) ∩ ((e.symm z + A.z) +ᵥ (A.Y : Set (E n)))
  by_cases hi : (interior Z).Nonempty
  · have h := cap_test hn hw hw' hp hc hs A B he hq (mul_nonneg ht hb) ht' (e.symm z+A.z) hi
    have hr : 0 ≤ volume.real Z / p.val := div_nonneg measureReal_nonneg p.property.1.le
    exact (Real.rpow_inv_natCast_pow hr (by omega : n ≠ 0)).symm.trans_le
      (pow_le_pow_left₀ (Real.rpow_nonneg hr _) h n)
  have hz0 : volume Z = 0 :=
    ((A.X+U').convex.inter (A.Y.convex.vadd _)).addHaar_eq_zero_iff_interior_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp hi)
  have hp' := p.property.1
  have h₀ : 0 ≤ capSupport μ ν A := by
    obtain ⟨h₁,h₂⟩ := cap_mixed_le hn hc hc.symm A
    exact (mul_nonneg hp'.le (Real.rpow_nonneg (div_nonneg A.Q.posM.le hp'.le) _)).trans
      (h₁.trans h₂)
  change volume.real Z / p.val ≤ _
  rw [Measure.real,hz0,ENNReal.toReal_zero,zero_div]
  positivity

end Dar.Cut
