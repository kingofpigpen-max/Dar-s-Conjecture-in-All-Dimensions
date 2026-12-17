module

public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Separating fields for compact graphs on the sphere

The nearest point of a convex fiber supplies a strict separator.
Compactness of the graph preserves strict separation locally, so
a continuous choice follows by a partition of unity. Orthogonal
projection onto the tangent spaces preserves the strict inequalities
on the zero level. A second use of compactness gives a uniform bound
in a neighborhood of that level.
-/

open Set Filter Metric Topology
open scoped RealInnerProductSpace

namespace Dar

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

local notation "S" => sphere (0 : V) 1

private theorem strict_separator {D : Set V} (hc : Convex ℝ D) (hd : IsClosed D)
    (hne : D.Nonempty) (hz : 0 ∉ D) : ∃ a : V, ∀ z ∈ D, 0 < ⟪a,z⟫ := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨a,ha,hm⟩ := exists_norm_eq_iInf_of_complete_convex hne hd.isComplete hc 0
  have hneq : a ≠ 0 := fun h => hz (h ▸ ha)
  refine ⟨a,fun z h => ?_⟩
  have he := (norm_eq_iInf_iff_real_inner_le_zero hc ha).mp hm z h
  rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at he
  linarith only [he,sq_pos_of_pos (norm_pos_iff.mpr hneq)]

/-- A continuous, globally strict separator before tangent projection. -/
theorem continuous_separator (D : S → Set V)
    (hg : IsCompact {p : S × V | p.2 ∈ D p.1}) (hc : ∀ u, Convex ℝ (D u))
    (hne : ∀ u, (D u).Nonempty) (hz : ∀ u, 0 ∉ D u) :
    ∃ Y : C(S,V), ∀ u, ∀ z ∈ D u, 0 < ⟪Y u,z⟫ := by
  let T (u : S) : Set V := {a | ∀ z ∈ D u, 0 < ⟪a,z⟫}
  have ht (u : S) : Convex ℝ (T u) := by
    intro a ha b hb s t hs ht hst z h
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    rcases hs.eq_or_lt with hs | hs
    · subst s
      rw [zero_add] at hst
      simpa only [hst,zero_mul,one_mul,zero_add] using hb z h
    · exact add_pos_of_pos_of_nonneg (mul_pos hs (ha z h)) (mul_nonneg ht (hb z h).le)
  apply exists_continuous_forall_mem_convex_of_local_const ht
  intro u
  have hd : IsClosed (D u) :=
    hg.isClosed.preimage (show Continuous (fun z : V => (u,z)) from
      continuous_const.prodMk continuous_id)
  obtain ⟨a,ha⟩ := strict_separator (hc u) hd (hne u) (hz u)
  let bad := {q : S × V | q.2 ∈ D q.1} ∩ {q | ⟪a,q.2⟫ ≤ 0}
  have hb : IsCompact bad :=
    hg.inter_right (isClosed_le (continuous_const.inner continuous_snd) continuous_const)
  have hu : u ∉ Prod.fst '' bad := by
    rintro ⟨⟨v,z⟩,⟨h,h'⟩,rfl⟩
    exact (ha z h).not_ge h'
  refine ⟨a,?_⟩
  filter_upwards [(hb.image continuous_fst).isClosed.isOpen_compl.mem_nhds hu] with v hv
  exact fun z h => lt_of_not_ge fun h' => hv ⟨(v,z),⟨h,h'⟩,rfl⟩

/-- A tangent field uniformly separating a strip around the zero level. -/
theorem separating_field (D : S → Set V) (f : S → ℝ)
    (hg : IsCompact {p : S × V | p.2 ∈ D p.1}) (hc : ∀ u, Convex ℝ (D u))
    (hne : ∀ u, (D u).Nonempty) (hz : ∀ u, 0 ∉ D u) (hf : Continuous f)
    (he : ∀ u, ∀ z ∈ D u, ⟪u.val,z⟫ = f u) :
    ∃ W : C(S,V), (∀ u, ⟪u.val,W u⟫ = 0) ∧
      ∃ d : ℝ, 0 < d ∧ ∀ u, |f u| ≤ d → ∀ z ∈ D u, d ≤ ⟪W u,z⟫ := by
  obtain ⟨Y,hY⟩ := continuous_separator D hg hc hne hz
  let W : C(S,V) := ⟨fun u => Y u - ⟪u.val,Y u⟫ • u.val,
    Y.continuous.sub ((continuous_subtype_val.inner Y.continuous).smul continuous_subtype_val)⟩
  have hw (u : S) : ⟪u.val,W u⟫ = 0 := by
    change ⟪u.val,Y u - ⟪u.val,Y u⟫ • u.val⟫ = 0
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp u.property,one_pow,mul_one,sub_self]
  let g (p : S × V) := max |f p.1| ⟪W p.1,p.2⟫
  have hg' : Continuous g := (hf.comp continuous_fst).abs.max
    ((W.continuous.comp continuous_fst).inner continuous_snd)
  have hp (p : S × V) (h : p.2 ∈ D p.1) : 0 < g p := by
    by_cases h0 : f p.1 = 0
    · apply lt_max_of_lt_right
      change 0 < ⟪Y p.1 - ⟪p.1.val,Y p.1⟫ • p.1.val,p.2⟫
      rw [inner_sub_left,real_inner_smul_left,he _ _ h,h0,mul_zero,sub_zero]
      exact hY _ _ h
    exact lt_max_of_lt_left (abs_pos.mpr h0)
  obtain ⟨b,hb,hl⟩ := hg.exists_forall_le' hg'.continuousOn hp
  refine ⟨W,hw,b/2,half_pos hb,fun u hu z hz => ?_⟩
  have hm : b ≤ max |f u| ⟪W u,z⟫ := hl (u,z) hz
  exact (half_lt_self hb).le.trans ((le_max_iff.mp hm).resolve_left
    (hu.trans_lt (half_lt_self hb)).not_ge)

end Dar
