module

public import Dar.ComponentForm
public import Dar.MixedLocal
public import Dar.Components
public import Dar.MixedAreaBound

@[expose] public section

/-!
# Connectedness of the upper level set

An open separation would give two nonnegative variations on disjoint
open sets. Locality determines the cross terms. The mixed area bound
makes both diagonal terms strictly positive. Balancing the two first
variations now contradicts Aleksandrov–Fenchel.
-/

open MeasureTheory Set Convex Filter
open scoped Pointwise

namespace Dar.Components
open Competitor

variable {j : ℕ} {β r : ℝ} {C K X Y : ConvexBody (E (j+1))} {O : Set (U (j+1))}

private theorem nonempty_upper (hβ : 0 ≤ β)
    (hv : β^(j+1) * volume.real (C : Set (E (j+1))) < volume.real (K : Set (E (j+1)))) :
    {u | β * h C u < h K u}.Nonempty := by
  by_contra he
  have hsub : K ≤ β • C := by
    refine ConvexBody.le_iff_forall_innerSupportFun_sphere_le.mpr (fun u => ?_)
    rw [ConvexBody.innerSupportFun_smul hβ]
    exact le_of_not_gt (fun h => he ⟨u,h⟩)
  have hh : volume.real (K : Set (E (j+1))) ≤ volume.real (↑(β • C) : Set (E (j+1))) :=
    measureReal_mono hsub (β • C).isCompact.measure_lt_top.ne
  rw [ConvexBody.coe_smul,Measure.real,Measure.real,Measure.addHaar_smul_of_nonneg volume hβ,
    finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hβ _)] at hh
  exact hv.not_ge hh

private noncomputable def diff (β : ℝ) (C X : ConvexBody (E (j+1))) (u : U (j+1)) :=
  h X u - β * h C u

private theorem int_diff (β : ℝ) (C X : ConvexBody (E (j+1))) (σ : Measure (U (j+1)))
    [IsFiniteMeasure σ] : Integrable (diff β C X) σ :=
  ((continuous_innerSupportFun_sphere X).sub
    (continuous_const.mul (continuous_innerSupportFun_sphere C))).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact

private theorem identity (hj : 1 ≤ j) (C X Y : ConvexBody (E (j+1))) (β : ℝ) :
    Q hj C X Y - β * Q hj C C Y = ∫ u, diff β C X u ∂mixed hj C Y := by
  have int (A : ConvexBody (E (j+1))) : Integrable (h A) (mixed hj C Y) :=
    (continuous_innerSupportFun_sphere A).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  unfold Q diff
  rw [integral_sub (int X) ((int C).const_mul β),integral_const_mul]

private theorem local_int (hj : 1 ≤ j) (ho : IsOpen O)
    (hx : ∀ u ∉ O, h X u = β * h C u) (hy : EqOn (h Y) (h K) O) :
    Q hj C X Y - β * Q hj C C Y = ∫ u, diff β C X u ∂mixed hj C K := by
  have he : (mixed hj C Y).restrict O = (mixed hj C K).restrict O :=
    mixedArea_local _ _ ho hy
  have hz : ∀ u ∉ O, diff β C X u = 0 := fun u hu => sub_eq_zero.mpr (hx u hu)
  rw [identity, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz, he,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]

private theorem cross (hj : 1 ≤ j) (ho : IsOpen O) (hc : 0 ∈ interior (C : Set (E (j+1))))
    (hb : 0 ≤ β) (hx : ∀ u ∉ O, h X u = β * h C u) (hy : ∀ u ∈ O, h Y u = β * h C u) :
    Q hj C X Y - β * Q hj C C Y = β * ∫ u, diff β C X u ∂area C := by
  have hh : EqOn (h Y) (h (β • C)) O := by
    intro u hu
    rw [hy u hu]
    exact (ConvexBody.innerSupportFun_smul hb C u.val).symm
  rw [local_int hj ho hx hh]
  have he : mixed hj C (β • C) = ENNReal.ofReal β • area C := by
    rw [← Q_base hj C hc]
    have hid : Function.update (fun _ : Fin j => C) ⟨0,hj⟩ C = (fun _ : Fin j => C) := by
      funext i; simp [Function.update_apply]
    unfold mixed
    rw [hid]
    exact mixedSurfaceAreaMeasure_update_smul (fun _ : Fin j => C) ⟨0,hj⟩ hb
  rw [he,integral_smul_measure, ENNReal.toReal_ofReal hb, smul_eq_mul]

private theorem diagonal (hj : 1 ≤ j) (ho : IsOpen O)
    (hsub : O ⊆ {u | β * h C u < h K u})
    (hx : ∀ u ∉ O, h X u = β * h C u) (hon : EqOn (h X) (h K) O)
    (hp : 0 < ∫ u, diff β C X u ∂area C) (hr : β < r) (hr' : 0 ≤ r)
    (hb : ENNReal.ofReal r • area C ≤ mixed hj C K) :
    β * (∫ u, diff β C X u ∂area C) < Q hj C X X - β * Q hj C C X := by
  have hnn (u : U (j+1)) : 0 ≤ diff β C X u := by
    apply sub_nonneg.mpr
    by_cases hu : u ∈ O
    · exact (show β * h C u < h K u from hsub hu).le.trans_eq (hon hu).symm
    · exact (hx _ hu).symm.le
  rw [local_int hj ho hx hon]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hr hp)
  have h := integral_mono_measure hb (Eventually.of_forall hnn) (int_diff β C X _)
  rwa [integral_smul_measure, ENNReal.toReal_ofReal hr',smul_eq_mul] at h

theorem superlevel_connected (hj : 1 ≤ j)
    (hc : 0 ∈ interior (C : Set (E (j+1)))) (hk : 0 ∈ interior (K : Set (E (j+1))))
    (hb : 1 ≤ β) (hr : β < r)
    (hvol : β^(j+1) * volume.real (C : Set (E (j+1))) < volume.real (K : Set (E (j+1))))
    (har : ENNReal.ofReal (r^j) • area C ≤ area K) :
    IsConnected {u | β * h C u < h K u} := by
  let U₀ := {u | β * h C u < h K u}
  have hu : IsOpen U₀ := isOpen_lt (continuous_const.mul (continuous_innerSupportFun_sphere C))
    (continuous_innerSupportFun_sphere K)
  have hβ := zero_lt_one.trans_le hb
  have hr₀ := (hβ.trans hr).le
  have hm : ENNReal.ofReal r • area C ≤ mixed hj C K :=
    mixed_area_bound hj hc hk hr₀ har ⟨0,hj⟩
  refine ⟨nonempty_upper hβ.le hvol,?_⟩
  intro A B oa ob hab na nb
  change U₀ ⊆ A ∪ B at hab
  by_contra he
  change ¬(U₀ ∩ (A ∩ B)).Nonempty at he
  have hdis (u) (hu : u ∈ U₀) : ¬(u ∈ A ∧ u ∈ B) := fun h => he ⟨u,hu,h⟩
  have ha : IsOpen (U₀ \ (U₀ ∩ A)) := by
    rw [show U₀ \ (U₀ ∩ A) = U₀ ∩ B by
      ext u
      simp only [Set.mem_sdiff,Set.mem_inter_iff]
      by_cases hu : u ∈ U₀
      · have hd := hdis u hu
        have hf : u ∈ A ∨ u ∈ B := hab hu
        tauto
      · tauto]
    exact hu.inter ob
  have hbb : IsOpen (U₀ \ (U₀ ∩ B)) := by
    rw [show U₀ \ (U₀ ∩ B) = U₀ ∩ A by
      ext u
      simp only [Set.mem_sdiff,Set.mem_inter_iff]
      by_cases hu : u ∈ U₀
      · have hd := hdis u hu
        have hf : u ∈ A ∨ u ∈ B := hab hu
        tauto
      · tauto]
    exact hu.inter oa
  obtain ⟨X,_,hxa,hxb,hx⟩ := component_body hc hb (hu.inter oa) na inter_subset_left ha
  obtain ⟨Y,_,hya,hyb,hy⟩ := component_body hc hb (hu.inter ob) nb inter_subset_left hbb
  have hX : Q hj C X C = (∫ u, diff β C X u ∂area C) + β * Q hj C C C := by
    apply sub_eq_iff_eq_add.mp
    rw [identity,Q_base hj C hc]
  have hY : Q hj C Y C = (∫ u, diff β C Y u ∂area C) + β * Q hj C C C := by
    apply sub_eq_iff_eq_add.mp
    rw [identity,Q_base hj C hc]
  exact disjoint_impossible hj C X Y hx hy hβ hX hY
    (diagonal hj (hu.inter oa) inter_subset_left hxb hxa hx hr hr₀ hm)
    (diagonal hj (hu.inter ob) inter_subset_left hyb hya hy hr hr₀ hm)
    (cross hj (hu.inter oa) hc hβ.le hxb (fun u ha =>
      hyb u fun hb => he ⟨u,ha.1,ha.2,hb.2⟩))
    (cross hj (hu.inter ob) hc hβ.le hyb (fun u hb =>
      hxb u fun ha => he ⟨u,hb.1,ha.2,hb.2⟩))

end Dar.Components
