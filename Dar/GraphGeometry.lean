module

public import Dar.Singular
public import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public section

/-!
# An open cover for the graph of an inward map

For a subset U of the sphere, a pair (x,y) is admissible if y lies
in U, or if x lies outside the closure of U and y differs from x.
Over the exterior, moving y to the antipode of x gives a homotopy
equivalence with the exterior itself.
-/

open Set Metric Topology

namespace Dar.Vanishing.Graph

noncomputable section

variable {X : Type} [TopologicalSpace X] (U : Set X)

/-- Admissible pairs form the union of a product and an open part of
the complement of the diagonal. -/
def pairs : Set (X × X) :=
  {p | p.2 ∈ U ∨ (p.1 ∉ closure U ∧ p.2 ≠ p.1)}

def exterior : Set ↥(pairs U) := {p | p.val.1 ∉ closure U}

def inside : Set ↥(pairs U) := {p | p.val.2 ∈ U}

abbrev overlap : Set ↥(exterior U) := Subtype.val ⁻¹' inside U

theorem open_exterior : IsOpen (exterior U) :=
  isClosed_closure.isOpen_compl.preimage continuous_subtype_val.fst

theorem open_inside (ho : IsOpen U) : IsOpen (inside U) :=
  ho.preimage continuous_subtype_val.snd

theorem cover : exterior U ∪ inside U = univ := by
  apply eq_univ_of_forall
  intro p
  exact p.property.elim Or.inr fun h => Or.inl h.1

def first : C(↥(exterior U),↥(closure U)ᶜ) :=
  ⟨fun p => ⟨p.val.val.1,p.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).fst.subtype_mk _⟩

def second : C(↥(pairs U),X) := ⟨fun p => p.val.2,continuous_subtype_val.snd⟩

theorem different (p : exterior U) : p.val.val.2 ≠ p.val.val.1 := by
  rcases p.val.property with hp | hp
  · intro he
    exact p.property (subset_closure (he ▸ hp))
  · exact hp.2

/-- On the overlap there is no diagonal to remove. -/
def overlapEquiv : ↥(overlap U) ≃ₜ (↥(closure U)ᶜ × ↥U) where
  toFun p := (first U p.val,⟨p.val.val.val.2,p.property⟩)
  invFun q := ⟨⟨⟨(q.1.val,q.2.val),Or.inl q.2.property⟩,q.1.property⟩,q.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((first U).continuous.comp continuous_subtype_val).prodMk
    ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).snd.subtype_mk _)
  continuous_invFun := ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _).subtype_mk _).subtype_mk _

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def segmentVec (t : unitInterval) (x y : sphere (0 : V) 1) : V :=
  t.val • y.val - (1-t.val) • x.val

/-- The segment from the antipode of x to y misses the nonnegative
ray through x whenever y differs from x. -/
private theorem avoids_ray (t : unitInterval) (x y : sphere (0 : V) 1) (hne : y ≠ x)
    (c : ℝ) (hc : 0 ≤ c) : segmentVec t x y ≠ c • x.val := by
  intro he
  have hh : t.val • y.val = (c + (1-t.val)) • x.val := by
    rw [add_smul]
    exact sub_eq_iff_eq_add.mp he
  have ht := congrArg norm hh
  rw [norm_smul,norm_smul,Real.norm_of_nonneg t.property.1,
    Real.norm_of_nonneg (add_nonneg hc (sub_nonneg.mpr t.property.2))] at ht
  simp only [show ‖x.val‖ = 1 by simp,show ‖y.val‖ = 1 by simp,mul_one] at ht
  rw [← ht] at hh
  have ht' : t.val ≠ 0 := by linarith
  have heq := congrArg (fun v : V => t.val⁻¹ • v) hh
  simp only [inv_smul_smul₀ ht'] at heq
  exact hne (Subtype.ext heq)

variable (A : Set ↥(sphere (0 : V) 1))

private def line (q : unitInterval × ↥(exterior A)) : V :=
  segmentVec q.1 q.2.val.val.1 q.2.val.val.2

private theorem line_ne (q : unitInterval × ↥(exterior A)) : line A q ≠ 0 := by
  simpa only [line,zero_smul] using
    avoids_ray q.1 _ _ (different A q.2) 0 le_rfl

private def deform (q : unitInterval × ↥(exterior A)) : sphere (0 : V) 1 :=
  ⟨NormedSpace.normalize (line A q),mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize (line_ne A q))⟩

private theorem deform_ne (q : unitInterval × ↥(exterior A)) :
    deform A q ≠ q.2.val.val.1 := by
  intro he
  have h : NormedSpace.normalize (line A q) = q.2.val.val.1.val := congrArg Subtype.val he
  apply avoids_ray q.1 _ _ (different A q.2) ‖line A q‖ (norm_nonneg _)
  rw [← h,NormedSpace.norm_smul_normalize]
  rfl

private def motion (q : unitInterval × ↥(exterior A)) : ↥(exterior A) :=
  ⟨⟨(q.2.val.val.1,deform A q),Or.inr ⟨q.2.property,deform_ne A q⟩⟩,q.2.property⟩

private theorem motion_continuous : Continuous (motion A) := by
  have hl : Continuous (line A) := by unfold line segmentVec; fun_prop
  have hd : Continuous (deform A) :=
    ((hl.norm.inv₀ fun q => norm_ne_zero_iff.mpr (line_ne A q)).smul hl).subtype_mk _
  exact (((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).fst.prodMk
    hd).subtype_mk _).subtype_mk _

/-- The exterior part of the graph space retracts onto the antipodal
section, by normalizing a straight segment in each punctured sphere. -/
def exteriorEquiv : ContinuousMap.HomotopyEquiv ↥(exterior A) ↥(closure A)ᶜ where
  toFun := first A
  invFun := ⟨fun x => ⟨⟨(x.val,-x.val),Or.inr ⟨x.property,by
    intro he
    have he' : -x.val.val = x.val.val := congrArg Subtype.val he
    have hz : (2 : ℝ) • x.val.val = 0 := by
      rw [two_smul]
      simpa only [he'] using neg_add_cancel x.val.val
    exact ne_zero_of_mem_unit_sphere x.val
      ((smul_eq_zero.mp hz).resolve_left (by norm_num))⟩⟩,x.property⟩,by fun_prop⟩
  left_inv := by
    refine ⟨{ toFun := motion A
              continuous_toFun := motion_continuous A
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro p
      apply Subtype.ext
      apply Subtype.ext
      refine Prod.ext rfl (Subtype.ext ?_)
      change NormedSpace.normalize ((0:ℝ) • p.val.val.2.val -
        (1-0:ℝ) • p.val.val.1.val) = -p.val.val.1.val
      rw [zero_smul,sub_zero,one_smul,zero_sub,NormedSpace.normalize_eq_self_of_norm_eq_one
        (by simp)]
    · intro p
      apply Subtype.ext
      apply Subtype.ext
      refine Prod.ext rfl (Subtype.ext ?_)
      change NormedSpace.normalize ((1:ℝ) • p.val.val.2.val -
        (1-1:ℝ) • p.val.val.1.val) = p.val.val.2.val
      rw [one_smul,sub_self,zero_smul,sub_zero,NormedSpace.normalize_eq_self_of_norm_eq_one
        (by simp)]
  right_inv := ContinuousMap.Homotopic.refl _

end

end Dar.Vanishing.Graph
