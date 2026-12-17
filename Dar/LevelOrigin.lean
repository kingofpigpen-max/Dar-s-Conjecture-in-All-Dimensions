module

public import Dar.SymmetricChoice
public import Dar.ShearNear
public import Dar.ShearRetract
public import Dar.Euler
public import Dar.Shift

@[expose] public section

/-!
# Levels for varying origins

Translation by the negative of the chosen origin preserves the contact
measures. The area ratio and the volumes therefore give a single
connectedness interval independent of the origin.
-/

open Set ConvexBody MeasureTheory Module
open scoped Pointwise RealInnerProductSpace

namespace Dar
open Competitor Components Schwarz Vanishing

namespace Configuration

variable {n : ℕ} {K L C : ConvexBody (E n)} {μ ν : Measure (U n)}

theorem origin_inside {z : E n} (hz : z ∈ interior (C : Set (E n))) :
    0 ∈ interior ((-z +ᵥ C) : Set (E n)) := by
  rw [coe_vadd,interior_vadd]
  exact mem_vadd_set.mpr ⟨z,hz,neg_add_cancel _⟩

theorem origin_area (hn : 0 < n) {z : E n} (h0 : 0 ∈ interior (C : Set (E n)))
    (hz : z ∈ interior (C : Set (E n))) : area (-z +ᵥ C) = area C := by
  unfold area
  rw [Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure hn _ (origin_inside hz),
    Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure hn _ h0, areaMeasure_vadd]

theorem origin_contacts (hn : 0 < n) {z : E n} (hz : z ∈ interior (C : Set (E n)))
    (hc : Contacts K L C μ ν) : Contacts (-z +ᵥ K) (-z +ᵥ L) (-z +ᵥ C) μ ν := by
  refine ⟨origin_inside hz,?_,?_,?_,?_,hc.balance⟩
  · rw [Measure.real,coe_vadd,measure_vadd]
    exact hc.unit
  · rw [origin_area hn hc.inside hz,hc.split]
  · filter_upwards [hc.left] with u hu
    exact (innerSupportFun_vadd _ _ _).trans
      ((congrArg (_ + ·) hu).trans (innerSupportFun_vadd _ _ _).symm)
  · filter_upwards [hc.right] with u hu
    exact (innerSupportFun_vadd _ _ _).trans
      ((congrArg (_ + ·) hu).trans (innerSupportFun_vadd _ _ _).symm)

theorem origin_face (z : E n) {u : U n} (hf : Prism.FaceContact C K μ u) :
    Prism.FaceContact (-z +ᵥ C) (-z +ᵥ K) μ u := by
  obtain ⟨x,hx,hxu,v,hv,hxv⟩ := hf
  refine ⟨-z+x,?_,?_,v,hv,?_⟩
  · rw [← SetLike.mem_coe,coe_vadd]
    exact mem_vadd_set.mpr ⟨_,hx,rfl⟩
  · rw [inner_add_left,hxu]
    exact (innerSupportFun_vadd _ _ _).symm
  · rw [inner_add_left,hxv]
    exact (innerSupportFun_vadd _ _ _).symm

variable {j r : ℕ} {w : ℝ} (A : Configuration w j r)

/-- Connectedness of both parts of the sphere, uniformly for every
choice of origin in the interior of the intersection. -/
theorem origin_connected :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ interior (A.C : Set (E (j+1))), ∀ γ ∈ Ioo (0:ℝ) δ,
      IsConnected (level (-z +ᵥ A.K) (-z +ᵥ A.C) (1+γ)) ∧
      IsConnected (level (-z +ᵥ A.K) (-z +ᵥ A.C) (1+γ))ᶜ := by
  let pos := A.selected.position
  have hn := Nat.succ_pos j
  have hj : 1 ≤ j := le_trans (by decide) A.dim
  obtain ⟨s,hs,ha,_,_⟩ := pos.mixed_area_comparison hj A.lower A.upper A.selected.minimum A.drop
  have hv := (pos.strict_volumes hn model A.lower A.upper A.selected.minimum A.drop).1
  rw [← pos.left] at hv
  let a := volume.real (A.K : Set (E (j+1))) ^ ((↑(j+1 : ℕ) : ℝ)⁻¹)
  have h₁ : 1 < a := Real.one_lt_rpow hv (by positivity)
  refine ⟨min s a - 1,sub_pos.mpr (lt_min hs h₁),?_⟩
  rintro z hz γ ⟨hγ,hγ'⟩
  have hβ : 1 ≤ 1+γ := by linarith
  obtain ⟨hbs,hba⟩ := lt_min_iff.mp (show 1+γ < min s a by linarith)
  have hin := origin_inside hz
  have hi := pos.inter.subset.trans inter_subset_left
  have hzK := interior_mono hi hz
  constructor
  · refine superlevel_connected hj hin (origin_inside hzK) hβ hbs ?_ ?_
    · simp only [Measure.real,coe_vadd,measure_vadd]
      change (1+γ)^(j+1) * volume.real (A.C : Set (E (j+1))) <
        volume.real (A.K : Set (E (j+1)))
      rw [pos.unit,mul_one]
      exact (pow_lt_pow_left₀ hba (zero_le_one.trans hβ) hn.ne').trans_eq
        (Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne')
    · rw [origin_area hn pos.inside hz,origin_area hn (interior_mono hi pos.inside) hzK]
      exact ha
  · have hc := origin_contacts hn hz A.contacts
    have he : {u | h (-z +ᵥ A.C) u < h (-z +ᵥ A.L) u} =
        {u | h A.C u < h A.L u} := by
      ext u
      simp only [h,mem_ofPred_eq,innerSupportFun_vadd,add_lt_add_iff_left]
    have hi' : (↑(-z +ᵥ A.C) : Set (E (j+1))) =
        (↑(-z +ᵥ A.K) : Set (E (j+1))) ∩ ↑(-z +ᵥ A.L) := by
      rw [coe_vadd,pos.inter,vadd_set_inter,coe_vadd,coe_vadd]
    obtain ⟨t,ht,ht'⟩ := A.connected
    have hl := (ht' 1 ⟨le_rfl,ht⟩).2.2.1
    simp only [one_mul] at hl
    have hμ := (pos.support_closure hj A.lower A.upper A.selected.minimum A.drop A.contacts).1
    have hf := Prism.all_faces_contact hn A.lower A.upper A.selected.minimum A.drop pos A.contacts
    have hconn := complement_connected hn hc hi' (he.symm ▸ hl) (he.symm ▸ hμ)
      (fun u => origin_face z (hf u).1) hβ
    simpa only [level,compl_ofPred,not_lt] using hconn

/-- A direction of first contact lies outside every positive level. -/
theorem origin_proper {z : E (j+1)} (hz : z ∈ interior (A.C : Set _))
    {γ : ℝ} (hγ : 0 < γ) :
    ¬ horizontal A.vertical ⊆ level (-z +ᵥ A.K) (-z +ᵥ A.C) (1+γ) := by
  have hn : A.μ.support.Nonempty := by
    by_contra hem
    have h := A.rank
    rw [← A.span,not_nonempty_iff_eq_empty.mp hem,image_empty,Submodule.span_empty,
      finrank_bot] at h
    have := A.large
    omega
  obtain ⟨u,hu⟩ := hn
  have hs : u.val ∈ A.S := A.span.le (Submodule.subset_span (mem_image_of_mem _ hu))
  have hc := origin_contacts (Nat.succ_pos j) hz A.contacts
  have he : h (-z +ᵥ A.C) u = h (-z +ᵥ A.K) u := Measure.support_subset_of_isClosed
    (isClosed_eq (Convex.continuous_innerSupportFun_sphere _)
      (Convex.continuous_innerSupportFun_sphere _)) hc.left hu
  have hp : 0 < h (-z +ᵥ A.C) u :=
    (innerSupportFun_pos_iff hc.inside).mpr (ne_zero_of_mem_unit_sphere u)
  intro hsub
  have hlt : (1+γ) * h (-z +ᵥ A.C) u < h (-z +ᵥ A.K) u := hsub hs
  exact hlt.not_ge (he.ge.trans (le_mul_of_one_le_left hp.le (by linarith)))

end Configuration
end Dar
