module

public import Dar.Competitor
import PaperLib.Geometry.Convex.Homothetic

@[expose] public section

/-!
# Patching support functions on a component

Above the support function of a smaller reference body, the directions
seen from any fixed exterior point form a connected set. This permits
the support function to be replaced on one relatively clopen subset
at a time. Each nonempty replacement gives a strictly positive first
mixed volume increment.
-/

open Convex MeasureTheory Set Metric Module
open scoped Pointwise RealInnerProductSpace

namespace Dar.Components

open Competitor

variable {n : ℕ} {C K X : ConvexBody (E n)} {β : ℝ} {O : Set (U n)}

/-- The strict separating directions of one point and one convex body
are the radial image of a convex cone that omits the origin. -/
theorem preconnected_cone (C : ConvexBody (E n)) (x : E n) :
    IsPreconnected {u : U n | h C u < ⟪x,u.val⟫} := by
  let A := {v : E n | C.innerSupportFun v < ⟪x,v⟫}
  have hA : Convex ℝ A := by
    intro v hv w hw a b ha hb hab
    change C.innerSupportFun v < ⟪x,v⟫ at hv
    change C.innerSupportFun w < ⟪x,w⟫ at hw
    obtain ⟨y,hy,he⟩ := C.exists_mem_inner_eq_innerSupportFun (a • v + b • w)
    have hv' := (C.inner_le_innerSupportFun v hy).trans_lt hv
    have hw' := (C.inner_le_innerSupportFun w hy).trans_lt hw
    change C.innerSupportFun _ < ⟪x,_⟫
    rw [← he, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    rcases ha.eq_or_lt with h0 | hpos
    · subst a
      simp only [zero_add] at hab
      simpa [hab] using hw'
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hv' hpos)
      (mul_le_mul_of_nonneg_left hw'.le hb)
  have hn (v : A) : v.val ≠ 0 := by
    intro he
    have hv : C.innerSupportFun v.val < ⟪x,v.val⟫ := v.property
    simp [he] at hv
  let p : A → U n := fun v => ⟨NormedSpace.normalize v.val,
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hn v))⟩
  have hp : Continuous p := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.norm.inv₀ (fun v => norm_ne_zero_iff.mpr (hn v))).smul
      continuous_subtype_val
  have hr : Set.range p = {u : U n | h C u < ⟪x,u.val⟫} := by
    ext u
    constructor
    · rintro ⟨v,rfl⟩
      have hv : C.innerSupportFun v.val < ⟪x,v.val⟫ := v.property
      have hi : 0 < ‖v.val‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hn v))
      change C.innerSupportFun (‖v.val‖⁻¹ • v.val) < ⟪x,‖v.val‖⁻¹ • v.val⟫
      rw [C.innerSupportFun_smul_of_nonneg _ hi.le, real_inner_smul_right]
      exact mul_lt_mul_of_pos_left hv hi
    · intro hu
      exact ⟨⟨u.val,hu⟩, Subtype.ext (NormedSpace.normalize_eq_self_of_norm_eq_one
        (mem_sphere_zero_iff_norm.mp u.property))⟩
  let : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hA.isPreconnected
  rw [← hr]
  exact isPreconnected_range hp

/-- The Wulff shape of the patched function attains every prescribed
support value, including those on the boundary of the patch. -/
private theorem patched_body (ho : IsOpen O) (hsub : O ⊆ {u | h C u < h K u})
    (hrest : IsOpen ({u | h C u < h K u} \ O)) :
    ∃ X : ConvexBody (E n), (C : Set (E n)) ⊆ (X : Set (E n)) ∧
      EqOn (h X) (h K) O ∧ (∀ u ∉ O, h X u = h C u) := by
  classical
  let f := O.piecewise (h K) (h C)
  have hf : h C ≤ f := by
    intro u
    by_cases hu : u ∈ O
    · rw [show f u = h K u from piecewise_eq_of_mem _ _ _ hu]
      exact le_of_lt (hsub hu)
    · exact (piecewise_eq_of_notMem _ _ _ hu).symm.le
  have hs : (C : Set (E n)) ⊆ wulffShape f := by
    rw [← wulffShape_innerSupportFun_eq C]
    exact wulffShape_le_of_le hf
  have hc : IsCompact (wulffShape f) := by
    have hbd : f ≤ fun u => max (h K u) (h C u) := by
      intro u
      by_cases hu : u ∈ O <;> simp [f, hu]
    exact (isCompact_wulffShape ((continuous_innerSupportFun_sphere K).max
      (continuous_innerSupportFun_sphere C))).of_isClosed_subset
        (isClosed_wulffShape _) (wulffShape_le_of_le hbd)
  let X : ConvexBody (E n) :=
    ⟨wulffShape f, convex_wulffShape _, hc, C.nonempty.mono hs⟩
  have hle (u : U n) : h X u ≤ f u :=
    ConvexBody.innerSupportFun_le_iff.mpr (fun _ hy => mem_wulffShape_iff.mp hy u)
  refine ⟨X, hs, ?_, ?_⟩
  · intro u hu
    have hfu : f u = h K u := by simp [f, hu]
    refine le_antisymm ((hle u).trans_eq hfu) ?_
    obtain ⟨x,hx,he⟩ := K.exists_mem_inner_eq_innerSupportFun u.val
    have hu' : h C u < ⟪x,u.val⟫ := (show h C u < h K u from hsub hu).trans_eq he.symm
    have hx' : x ∈ X := by
      apply mem_wulffShape_iff.mpr
      intro v
      by_cases hv : v ∈ O
      · rw [show f v = h K v by simp [f,hv]]
        exact K.inner_le_innerSupportFun _ hx
      rw [show f v = h C v by simp [f,hv]]
      by_contra! hv'
      let R := {w | h C w < h K w} \ O
      have hcover : {w : U n | h C w < ⟪x,w.val⟫} ⊆ O ∪ R := by
        intro w hw
        by_cases hm : w ∈ O
        · exact Or.inl hm
        exact Or.inr ⟨lt_of_lt_of_le hw (K.inner_le_innerSupportFun _ hx), hm⟩
      obtain ⟨_,_,hw,_,hw'⟩ := preconnected_cone C x O R ho hrest hcover ⟨u,hu',hu⟩
        ⟨v,hv',lt_of_lt_of_le hv' (K.inner_le_innerSupportFun _ hx),hv⟩
      exact hw' hw
    exact he.symm.le.trans (X.inner_le_innerSupportFun _ hx')
  · intro u hu
    refine le_antisymm ((hle u).trans_eq (by simp [f, hu])) ?_
    exact ConvexBody.innerSupportFun_le_iff.mpr (fun _ hx =>
      X.inner_le_innerSupportFun _ (hs hx))

/-- A strict enlargement of a dilate increases the first mixed volume
with the undilated body. -/
theorem integral_pos_of_enlargement (hc : (0 : E n) ∈ interior (C : Set (E n)))
    (hb : 0 < β) (hsub : (↑(β • C) : Set (E n)) ⊆ (X : Set (E n)))
    (u : U n) (hu : β * h C u < h X u) :
    0 < ∫ v, (h X v - β * h C v) ∂area C := by
  have hn : 0 < n := by
    cases n with
    | zero =>
      have hnorm := mem_sphere_zero_iff_norm.mp u.property
      simp [Subsingleton.elim u.val 0] at hnorm
    | succ => exact Nat.succ_pos _
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hi : (0 : E n) ∈ interior (↑(β • C) : Set (E n)) := by
    rw [ConvexBody.coe_smul, interior_smul₀ hb.ne']
    exact ⟨0, hc, smul_zero _⟩
  have hv : β ^ n * volume.real (C : Set (E n)) < volume.real (X : Set (E n)) := by
    have hscale : volume.real (↑(β • C) : Set (E n)) = β ^ n * volume.real (C : Set (E n)) := by
      rw [ConvexBody.coe_smul, Measure.real, Measure.addHaar_smul_of_nonneg volume hb.le,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hb _).le]
      rfl
    rw [← hscale]
    by_contra! hvol
    have he := PaperLib.Convex.eq_of_subset_of_volume_real_le (β • C).isCompact.isClosed
      X.convex ⟨0,hi⟩ hsub X.isCompact.isBounded hvol
    have hle : h X u ≤ (β • C).innerSupportFun u.val :=
      ConvexBody.innerSupportFun_le_iff.mpr fun _ hx =>
        ConvexBody.inner_le_innerSupportFun _ (he.symm.subset hx)
    rw [ConvexBody.innerSupportFun_smul hb.le] at hle
    exact hu.not_ge hle
  have hpos : 0 < volume.real (C : Set (E n)) :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume ⟨0,hc⟩).ne'
      C.isCompact.measure_lt_top.ne
  have : IsFiniteMeasure (area C) := isFiniteMeasure_lpSurfaceAreaMeasure 1 C
  have hint (B : ConvexBody (E n)) : Integrable (h B) (area C) :=
    (continuous_innerSupportFun_sphere B).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have hself := inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self 1 C hc
  simp only [Real.rpow_one, finrank_euclideanSpace_fin] at hself
  change (n : ℝ)⁻¹ * (∫ v, h C v ∂area C) = volume.real (C : Set (E n)) at hself
  have hfirst := classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one C X hc
  rw [finrank_euclideanSpace_fin] at hfirst
  change volume.real (C : Set (E n)) ^ (n-1) * volume.real (X : Set (E n)) ≤
    ((n : ℝ)⁻¹ * (∫ v, h X v ∂area C)) ^ n at hfirst
  rw [integral_sub (hint X) ((hint C).const_mul β), integral_const_mul, sub_pos]
  by_contra! hle
  have hx : 0 ≤ ∫ v, h X v ∂area C := by
    apply integral_nonneg
    intro v
    simpa [h] using X.inner_le_innerSupportFun v.val (hsub (interior_subset hi))
  have hbound := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (n : ℝ)⁻¹)
  rw [mul_left_comm, hself] at hbound
  have hh := hfirst.trans (pow_le_pow_left₀ (mul_nonneg (by positivity) hx) hbound n)
  have he : (β * volume.real (C : Set (E n))) ^ n =
      volume.real (C : Set (E n)) ^ (n-1) * (β ^ n * volume.real (C : Set (E n))) := by
    rw [mul_pow, mul_left_comm, ← pow_succ, Nat.sub_add_cancel hn]
  rw [he] at hh
  exact (mul_lt_mul_of_pos_left hv (pow_pos hpos _)).not_ge hh

/-- Patch on a nonempty relatively clopen subset of the strict
superlevel set. Its complement in the sphere need not be open. -/
theorem component_body (hc : (0 : E n) ∈ interior (C : Set (E n)))
    (hb : 1 ≤ β) (ho : IsOpen O) (hne : O.Nonempty)
    (hsub : O ⊆ {u | β * h C u < h K u})
    (hrest : IsOpen ({u | β * h C u < h K u} \ O)) :
    ∃ X : ConvexBody (E n), (0 : E n) ∈ interior (X : Set (E n)) ∧
      EqOn (h X) (h K) O ∧ (∀ u ∉ O, h X u = β * h C u) ∧
      0 < ∫ u, (h X u - β * h C u) ∂area C := by
  have hβ : 0 < β := zero_lt_one.trans_le hb
  have he : h (β • C) = fun u => β * h C u :=
    funext fun u => ConvexBody.innerSupportFun_smul hβ.le _ _
  have hs : {u | h (β • C) u < h K u} = {u | β * h C u < h K u} := by rw [he]
  obtain ⟨X,hCX,hon,hoff⟩ := patched_body (C := β • C) (K := K) ho
    (hs.symm ▸ hsub) (hs.symm ▸ hrest)
  rw [he] at hoff
  refine ⟨X, interior_mono hCX ?_, hon, hoff, ?_⟩
  · rw [ConvexBody.coe_smul, interior_smul₀ hβ.ne']
    exact ⟨0, hc, smul_zero _⟩
  obtain ⟨u,hu⟩ := hne
  exact integral_pos_of_enlargement hc hβ hCX u
    ((show β * h C u < h K u from hsub hu).trans_eq (hon hu).symm)

end Dar.Components
