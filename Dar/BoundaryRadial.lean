module

public import Dar.BoundaryVariation

@[expose] public section

/-!
# First variation of a radial distance

Each perturbed boundary point makes at least one constraint sharp.
At a regular limiting point every choice of such directions converges
to the unique outer normal. Testing the old and new constraints in
these two directions bounds the difference quotient on both sides.
-/

open MeasureTheory Metric Set Convex ConvexBody Filter Topology
open scoped RealInnerProductSpace

namespace Dar.Boundary
open Competitor

variable {n : ℕ} {K : ConvexBody (E n)} {F : U n × E n → ℝ}

private theorem active {t : ℝ} (hF : Test F) {x : E n} (hx : x ∈ frontier (varySet K F t)) :
    ∃ u : U n, K.innerSupportFun u.val ≤ ⟪x,u.val⟫ + t * F (u,x) := by
  let S : Set (E n × U n) :=
    {p | K.innerSupportFun p.2.val ≤ ⟪p.1,p.2.val⟫ + t * F (p.2,p.1)}
  have hc : IsClosed S :=
    isClosed_le ((continuous_innerSupportFun_sphere K).comp continuous_snd)
      ((continuous_fst.inner (continuous_subtype_val.comp continuous_snd)).add
        (continuous_const.mul (hF.cont.comp continuous_swap)))
  have ho := (isClosedMap_fst_of_compactSpace S hc).isOpen_compl
  by_contra h
  apply hx.2
  have hx' : x ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨⟨y,u⟩,hu,rfl⟩
    exact h ⟨u,hu⟩
  exact mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset (ho.mem_nhds hx')
    fun y hy u => le_of_not_ge fun hu => hy ⟨(y,u),hu,rfl⟩

private theorem tendsto_active (hF : Test F) {x : E n} {v : U n}
    (hx : x ∈ frontier (K : Set (E n))) (hv : ∀ w : U n, K.IsOuterNormal x w.val → w = v)
    {y : ℝ → E n} {w : ℝ → U n} (hy : Tendsto y (𝓝[>] 0) (𝓝 x))
    (hw : ∀ᶠ t in 𝓝[>] (0:ℝ), K.innerSupportFun (w t).val ≤
      ⟪y t,(w t).val⟫ + t * F (w t,y t)) :
    Tendsto w (𝓝[>] 0) (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let S : Set ((ℝ × E n) × U n) := {p | ε ≤ dist p.2 v ∧
    K.innerSupportFun p.2.val ≤ ⟪p.1.2,p.2.val⟫ + p.1.1 * F (p.2,p.1.2)}
  have hc : IsClosed S := by
    have h1 : Continuous (fun p : (ℝ × E n) × U n => p.1.2) := by fun_prop
    exact (isClosed_le continuous_const (continuous_snd.dist continuous_const)).inter
      (isClosed_le ((continuous_innerSupportFun_sphere K).comp continuous_snd)
        ((h1.inner (continuous_subtype_val.comp continuous_snd)).add
          ((continuous_fst.comp continuous_fst).mul
            (hF.cont.comp (continuous_snd.prodMk h1)))))
  have h0 : ((0:ℝ),x) ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨⟨⟨t,z⟩,u⟩,hu,he⟩
    change (t,z) = ((0:ℝ),x) at he
    obtain ⟨ht,hz⟩ := Prod.mk.inj he
    subst t z
    have hs : K.innerSupportFun u.val ≤ ⟪x,u.val⟫ := by
      simpa using hu.2
    have heq : u = v := by
      apply hv
      rw [ConvexBody.isOuterNormal_def]
      refine ⟨hx,mem_sphere_zero_iff_norm.mp u.property,fun a ha => ?_⟩
      rw [real_inner_comm a u.val,real_inner_comm x u.val]
      exact (K.inner_le_innerSupportFun _ ha).trans hs
    exact (not_lt.mpr hu.1) (show dist u v < ε by simpa [heq])
  have ha := (isClosedMap_fst_of_compactSpace S hc).isOpen_compl.mem_nhds h0
  have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [(hid.prodMk_nhds hy).eventually ha, hw] with t ht he
  exact lt_of_not_ge fun hd => ht ⟨((t,y t),w t),⟨hd,he⟩,rfl⟩

variable [NeZero n]

/-- At each regular radial point, the inward normal speed is the
prescribed test evaluated at that point. -/
theorem radial_deriv (hK : (0 : E n) ∈ interior (K : Set (E n))) (hF : Test F)
    {u : U n} (hd : DifferentiableAt ℝ (radialExt (K : Set (E n))) u.val) :
    let x := radialBoundaryMap (K : Set (E n)) u
    HasDerivWithinAt (fun t => radialFun (vary K F t : Set (E n)) u.val)
      (-F (normal K x,x) / radialCosAngle (K : Set (E n)) u) (Ici 0) 0 := by
  classical
  intro x
  let v := normal K x
  let y (t : ℝ) := radialBoundaryMap (vary K F t : Set (E n)) u
  have hx : x ∈ frontier (K : Set (E n)) := (isOuterNormal_radialGaussMap K hK u).mem_frontier
  have hv : K.IsOuterNormal x v.val := normal_spec ⟨0,hK⟩ hx
  have hcos : radialCosAngle (K : Set (E n)) u = ⟪u.val,v.val⟫ := by
    apply radialCosAngle_eq_inner_of_support K.isCompact hK hd hv.norm_eq_one
    intro a ha
    rw [inner_sub_left,sub_nonpos,real_inner_comm v.val a,real_inner_comm v.val _]
    exact hv.inner_le ha
  have hp : 0 < ⟪u.val,v.val⟫ := hcos ▸ radialCosAngle_pos K.isCompact hK u
  have hs : K.innerSupportFun v.val = ⟪x,v.val⟫ := by
    rw [innerSupportFun_eq_radialFun_mul_radialCosAngle K hK hd hv,hcos]
    exact (real_inner_smul_left _ _ _).symm
  obtain ⟨_,_,h⟩ := eventually_vary hK hF
  have hy : Tendsto y (𝓝[>] 0) (𝓝 x) :=
    ((tendstoUniformly_radialBoundaryMap_of_tendsto (tendsto_vary hK hF) hK).tendsto_at u).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hfront : ∀ᶠ t in 𝓝[>] (0:ℝ), y t ∈ frontier (varySet K F t) ∧ y t ∈ varySet K F t := by
    filter_upwards [h.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)] with t ht
    rw [← ht.2.1]
    have ha := isOuterNormal_radialGaussMap (vary K F t) ht.2.2.2 u
    exact ⟨ha.mem_frontier,ha.mem⟩
  let P (t : ℝ) (w : U n) := K.innerSupportFun w.val ≤ ⟪y t,w.val⟫ + t * F (w,y t)
  let w (t : ℝ) := if ht : ∃ a, P t a then ht.choose else v
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), P t (w t) := by
    filter_upwards [hfront] with t ht
    have ha : ∃ a, P t a := active hF ht.1
    simp only [w,ha,dite_true]
    exact ha.choose_spec
  have hw' : Tendsto w (𝓝[>] 0) (𝓝 v) :=
    tendsto_active hF hx (fun a ha =>
      eq_of_isOuterNormal_radialBoundaryMap_of_differentiableAt K hK hd ha hv) hy hw
  have hi : Tendsto (fun t => ⟪u.val,(w t).val⟫) (𝓝[>] 0) (𝓝 ⟪u.val,v.val⟫) :=
    tendsto_const_nhds.inner (continuous_subtype_val.continuousAt.tendsto.comp hw')
  have hlo := ((hF.cont.continuousAt.tendsto.comp (hw'.prodMk_nhds hy)).neg).div hi hp.ne'
  have hhi := ((hF.cont.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := v)).prodMk_nhds hy)).neg).div_const ⟪u.val,v.val⟫
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left,hcos]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [hw,hi.eventually (lt_mem_nhds hp),self_mem_nhdsWithin] with t ht ht' ht0
    change 0 < t at ht0
    rw [slope_def_field,sub_zero,vary_zero]
    apply (div_le_div_iff₀ ht' ht0).mpr
    have ha := (K.inner_le_innerSupportFun _ hv.mem).trans ht
    dsimp only [Function.comp_apply,x,y,radialBoundaryMap_def] at ha ⊢
    rw [real_inner_smul_left,real_inner_smul_left] at ha
    linarith only [ha]
  · filter_upwards [hfront,self_mem_nhdsWithin] with t ht ht0
    change 0 < t at ht0
    rw [slope_def_field,sub_zero,vary_zero]
    apply (div_le_div_iff₀ ht0 hp).mpr
    have ha := (ht.2 v).trans_eq hs
    dsimp only [Function.comp_apply,x,y,radialBoundaryMap_def] at ha ⊢
    rw [real_inner_smul_left,real_inner_smul_left] at ha
    linarith only [ha]

end Dar.Boundary
