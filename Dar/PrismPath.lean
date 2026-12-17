module

public import Dar.PrismContacts

@[expose] public section

/-!
# Radial paths to the contact support

If hK ≤ β hC at a direction u, choose a point of C(u) on a supporting
plane with normal v from the first contact measure. The entire segment
from u to v lies in an open half-space and the support inequality is
preserved on that segment. Its radial projection gives the required path.
-/

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace

namespace Dar.Prism
open Competitor

variable {n : ℕ} {w β : ℝ} {K L C : ConvexBody (E n)}
  {P : Bodies n} {μ ν : Measure (U n)} {u v : U n}

/-- The closed complement of the open set of normals at level β−1. -/
def sublevel (K C : ConvexBody (E n)) (β : ℝ) : Set (U n) :=
  {u | h K u ≤ β * h C u}

theorem sublevel_closed (K C : ConvexBody (E n)) (β : ℝ) : IsClosed (sublevel K C β) :=
  isClosed_le (Convex.continuous_innerSupportFun_sphere K)
    (continuous_const.mul (Convex.continuous_innerSupportFun_sphere C))

/-- The radial projection of the segment joining two normals. -/
theorem join_of_incidence (hβ : 1 ≤ β) (h₀ : 0 ∈ interior (C : Set (E n)))
    (hK : (C : Set (E n)) ⊆ K) (hu : u ∈ sublevel K C β)
    {x : E n} (hx : x ∈ C) (hx₁ : ⟪x,u.1⟫ = h C u) (hx₂ : ⟪x,v.1⟫ = h K v) :
    JoinedIn (sublevel K C β) u v := by
  have hu' : 0 < ⟪x,u.1⟫ := hx₁.symm ▸
    (ConvexBody.innerSupportFun_pos_iff h₀).mpr (ne_zero_of_mem_unit_sphere u)
  have hv' : 0 < ⟪x,v.1⟫ := by
    rw [hx₂]
    exact (ConvexBody.innerSupportFun_pos_iff (interior_mono hK h₀)).mpr
      (ne_zero_of_mem_unit_sphere v)
  let a : unitInterval → E n := fun t => (1 - (t : ℝ)) • u.1 + (t : ℝ) • v.1
  have ha : Continuous a :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hne (t : unitInterval) : ‖a t‖ ≠ 0 := by
    have hpos : 0 < ⟪x,a t⟫ := by
      rw [show a t = _ from rfl, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rcases t.2.1.eq_or_lt with h | h
      · simpa [← h] using hu'
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) hu'.le) (mul_pos h hv')
    exact norm_ne_zero_iff.mpr (fun he => hpos.ne' (by rw [he, inner_zero_right]))
  have hunit (t : unitInterval) : ‖a t‖⁻¹ • a t ∈ U n := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (hne t)]
  let γ : unitInterval → U n := fun t => ⟨_, hunit t⟩
  have hγ : Continuous γ := ((ha.norm.inv₀ hne).smul ha).subtype_mk hunit
  have hstart : γ 0 = u := by
    apply Subtype.ext
    change ‖a 0‖⁻¹ • a 0 = u.1
    simp [a, mem_sphere_zero_iff_norm.mp u.2]
  have hend : γ 1 = v := by
    apply Subtype.ext
    change ‖a 1‖⁻¹ • a 1 = v.1
    simp [a, mem_sphere_zero_iff_norm.mp v.2]
  refine ⟨⟨⟨γ,hγ⟩,hstart,hend⟩, fun t => ?_⟩
  have hnon : 0 ≤ β := zero_le_one.trans hβ
  have hk : K.innerSupportFun (a t) ≤ β * C.innerSupportFun (a t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (ConvexBody.inner_le_innerSupportFun (a t) hx) hnon)
    apply ConvexBody.innerSupportFun_le_iff.mpr
    intro y hy
    have h₁ : ⟪y,u.1⟫ ≤ β * ⟪x,u.1⟫ := hx₁.symm ▸
      ((K.inner_le_innerSupportFun u.1 hy).trans hu)
    have h₂ : ⟪y,v.1⟫ ≤ β * ⟪x,v.1⟫ :=
      ((K.inner_le_innerSupportFun v.1 hy).trans_eq hx₂.symm).trans
        (le_mul_of_one_le_left hv'.le hβ)
    unfold a
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left h₂ t.2.1)).trans_eq (by ring)
  change K.innerSupportFun (‖a t‖⁻¹ • a t) ≤ β * C.innerSupportFun (‖a t‖⁻¹ • a t)
  have hnn := inv_nonneg.mpr (norm_nonneg (a t))
  rw [K.innerSupportFun_smul_of_nonneg _ hnn, C.innerSupportFun_smul_of_nonneg _ hnn,
    mul_left_comm β]
  exact mul_le_mul_of_nonneg_left hk hnn

/-- Each path component of the closed sublevel meets the contact support. -/
theorem join_support (hn : 0 < n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (hd : (model.data w).D n < 1)
    (pos : Position P K L C) (hc : Contacts K L C μ ν)
    (hβ : 1 ≤ β) (hu : u ∈ sublevel K C β) :
    ∃ v ∈ μ.support, JoinedIn (sublevel K C β) u v := by
  obtain ⟨x,hx,he,v,hv,hv'⟩ := (all_faces_contact hn hw hw' hp hd pos hc u).1
  exact ⟨v,hv,join_of_incidence hβ hc.inside (pos.inter.subset.trans inter_subset_left)
    hu hx he hv'⟩

/-- A connected subset of the coincidence set containing the contact
support suffices for connectedness of the entire sublevel. -/
theorem sublevel_connected (hn : 0 < n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (hd : (model.data w).D n < 1)
    (pos : Position P K L C) (hc : Contacts K L C μ ν) (hβ : 1 ≤ β)
    {H : Set (U n)} (hconn : IsConnected H) (hs : μ.support ⊆ H)
    (he : ∀ v ∈ H, h K v = h C v) : IsConnected (sublevel K C β) := by
  have hsub : H ⊆ sublevel K C β := by
    intro v hv
    change h K v ≤ β * h C v
    rw [he v hv]
    exact le_mul_of_one_le_left
      ((ConvexBody.innerSupportFun_pos_iff hc.inside).mpr (ne_zero_of_mem_unit_sphere v)).le hβ
  obtain ⟨x,hx⟩ := hconn.nonempty
  have heq : sublevel K C β = connectedComponentIn (sublevel K C β) x := by
    refine Subset.antisymm ?_ (connectedComponentIn_subset _ _)
    intro y hy
    obtain ⟨v,hv,γ,hγ⟩ := join_support hn hw hw' hp hd pos hc hβ hy
    have hv' := hconn.isPreconnected.subset_connectedComponentIn hx hsub (hs hv)
    rw [connectedComponentIn_eq hv']
    exact (isPreconnected_range γ.continuous).subset_connectedComponentIn γ.target_mem_range
      (range_subset_iff.mpr hγ) γ.source_mem_range
  exact ⟨⟨x,hsub hx⟩, heq.symm ▸ isPreconnected_connectedComponentIn⟩

end Dar.Prism
