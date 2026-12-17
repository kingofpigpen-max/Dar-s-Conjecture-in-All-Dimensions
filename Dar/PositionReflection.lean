module

public import Dar.SymmetricChoice
public import Dar.CapSupportBound
public import Dar.MaximumSet

@[expose] public section

/-!
# Reflection and the position of a maximal intersection

The vertical component of the translating vector can be identified
without a local formula for the area of a fiber. Reflection preserves
the two bodies and the intersection. The area measure of the latter
cannot be concentrated on an equator.
-/

open MeasureTheory Set ConvexBody Metric Filter Topology
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Dar
open Competitor Cut Schwarz

variable {n : ℕ} {W : Submodule ℝ (E n)} {X K L C : ConvexBody (E n)} {P : Bodies n}

theorem Schwarz.HasRoundFibers.reflect {f : Wᗮ → ℝ} (hf : HasRoundFibers W X f)
    {z : E n} (hz : z ∈ X) : Wᗮ.reflection z ∈ X := by
  let x := Wᗮ.orthogonalProjectionOnto z
  let y := W.orthogonalProjectionOnto z
  have he : (x : E n) + (y : E n) = z := decompose W z
  have hy : y ∈ fiber W (X : Set (E n)) x := by
    change (x : E n) + (y : E n) ∈ X
    rwa [he]
  have hy' : -y ∈ fiber W (X : Set (E n)) x := by
    have hh := hf x ⟨y,hy⟩
    rw [hh] at hy ⊢
    simpa [Metric.mem_closedBall] using hy
  rw [← he,map_add,Submodule.reflection_mem_subspace_eq_self x.property,
    Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg y.property]
  exact hy'

private theorem no_equator (hn : 2 ≤ n) (pos : Position P K L C) {d : E n}
    (hd : ∀ᵐ u ∂areaMeasure (n-1) C, ⟪d,u.val⟫ = 0) : d = 0 := by
  by_contra h
  let u : U n := ⟨‖d‖⁻¹ • d,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖d‖⁻¹),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr h)])⟩
  let p : Ioo (0:ℝ) 1 := ⟨1/2,by constructor <;> norm_num⟩
  let hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  let A := capBody hC u p
  let s := areaMeasure (n-1) A
  have hm := faceMass_pos hn pos u p
  have hp : 0 < s.real {-u} := hm
  have ho : (∫ v, ⟪d,v.val⟫ ∂old A (-u)) = 0 := by
    rw [integral_congr_ae (show (fun v : U n => ⟪d,v.val⟫) =ᵐ[old A (-u)] fun _ => 0 from
      (ae_mono (old_cap_le hC u p)) hd),integral_zero]
  have hi (μ : Measure (U n)) [IsFiniteMeasure μ] :
      Integrable (fun v : U n => ⟪d,v.val⟫) μ :=
    (continuous_const.inner continuous_subtype_val).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have ht : IsFiniteMeasure (s {-u} • Measure.dirac (-u)) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  have he := integral_inner_areaMeasure_eq_zero (n-1) A d
  rw [← old_add_new A (-u),integral_add_measure (hi _) (hi (s {-u} • Measure.dirac (-u))),
    ho,zero_add,integral_smul_measure,integral_dirac,smul_eq_mul] at he
  have hu : ⟪d,(-u).val⟫ = 0 := (mul_eq_zero.mp he).resolve_left hp.ne'
  change ⟪d,-(‖d‖⁻¹ • d)⟫ = 0 at hu
  rw [inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hu
  exact (ne_of_lt (neg_neg_of_pos (by positivity : 0 < ‖d‖⁻¹ * ‖d‖^2))) hu

private theorem shift_contact {d : E n} {μ ν : Measure (U n)} (hc : Contacts K L C μ ν)
    (hd : ∀ x ∈ C, x+d ∈ L) : ∀ᵐ u ∂ν, ⟪d,u.val⟫ = 0 := by
  have := hc.symm.finite
  have hi : Integrable (fun u : U n => u.val) ν :=
    continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have h0 : 0 ≤ᵐ[ν] fun u => -⟪d,u.val⟫ := by
    filter_upwards [hc.right] with u hu
    obtain ⟨x,hx,he⟩ := C.exists_mem_inner_eq_innerSupportFun u.val
    have h := L.inner_le_innerSupportFun u.val (hd x hx)
    unfold Competitor.h at hu
    rw [inner_add_left,he,hu] at h
    exact neg_nonneg.mpr (by linarith)
  have he : (∫ u : U n, -⟪d,u.val⟫ ∂ν) = 0 := by
    rw [integral_neg,integral_inner hi,hc.balance,inner_zero_right,neg_zero]
  have hh := (integral_eq_zero_iff_of_nonneg_ae h0 (hi.const_inner d).neg).mp he
  exact hh.mono fun _ h => neg_eq_zero.mp h

namespace Configuration

variable {j r : ℕ} {w : ℝ} (A : Configuration w j r)

theorem reflection_mem (ha : A.Affine) :
    (∀ x ∈ A.K, A.S.reflection x ∈ A.K) ∧ (∀ x ∈ A.L, A.S.reflection x ∈ A.L) ∧
      (∀ x ∈ A.C, A.S.reflection x ∈ A.C) := by
  by_cases hd : 0 < Module.finrank ℝ A.vertical
  · obtain ⟨_,_,_,_,_,hk,hl,hc⟩ := ha hd
    exact ⟨fun _ => hk.reflect,fun _ => hl.reflect,fun _ => hc.reflect⟩
  · have he : A.vertical = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos hd)
    have hs : A.S = ⊤ := by change A.verticalᗮ = _; simp [he]
    have h (x : E (j+1)) : A.S.reflection x = x :=
      Submodule.reflection_mem_subspace_eq_self (hs.symm ▸ Submodule.mem_top)
    simp only [h,imp_self,implies_true,and_self]

theorem reflected_displacement (ha : A.Affine) {d : E (j+1)}
    (hd : ∀ x ∈ A.C, x+d ∈ A.L) : A.S.reflection d = d := by
  obtain ⟨_,hl,hc⟩ := A.reflection_mem ha
  have hr : ∀ x ∈ A.C, x+A.S.reflection d ∈ A.L := by
    intro x hx
    have h := hl _ (hd _ (hc x hx))
    rwa [map_add,Submodule.reflection_reflection] at h
  apply sub_eq_zero.mp
  apply no_equator (Nat.le_succ_of_le A.dim) A.selected.position
  have he := A.contacts.split
  rw [area,Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure (Nat.succ_pos j) A.C A.contacts.inside] at he
  rw [he,ae_add_measure_iff]
  constructor
  · filter_upwards [Measure.support_mem_ae (μ := A.μ)] with u hu
    have h : u.val ∈ A.S := by
      unfold S
      rw [← A.span]
      exact Submodule.subset_span ⟨u,hu,rfl⟩
    rw [inner_sub_left,LinearIsometryEquiv.inner_map_eq_flip,Submodule.reflection_symm,
      Submodule.reflection_mem_subspace_eq_self h,sub_self]
  · filter_upwards [shift_contact A.contacts hd,shift_contact A.contacts hr] with u hu hv
    rw [inner_sub_left,hv,hu,sub_self]

end Configuration
end Dar
