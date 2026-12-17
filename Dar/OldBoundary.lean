module

public import Dar.MixedLocal
public import Dar.CutValuation

@[expose] public section

/-!
# The part of the boundary inherited by a cap

At an interior cut the opposite facet is unchanged in each piece.
Valuation therefore identifies the new facets with the two atoms of
the planar section. Removing them leaves a splitting of the original
area measure. The volume identity then forces equality of the support
functions almost everywhere on each inherited part.
-/

open MeasureTheory Set Filter ConvexBody
open scoped Topology ENNReal Pointwise RealInnerProductSpace

namespace Dar.Cut
open Competitor

variable {n : ℕ} {C A B F : ConvexBody (E n)}

/-- The inherited measure of a piece whose new face has outer normal u. -/
noncomputable def old (A : ConvexBody (E n)) (u : U n) : Measure (U n) :=
  (areaMeasure (n-1) A).restrict {u}ᶜ

instance (A : ConvexBody (E n)) (u : U n) : IsFiniteMeasure (old A u) := by
  unfold old
  infer_instance

theorem old_add_new (A : ConvexBody (E n)) (u : U n) :
    old A u + (areaMeasure (n-1) A {u}) • Measure.dirac u = areaMeasure (n-1) A := by
  rw [old, ← Measure.restrict_singleton]
  exact Measure.restrict_compl_add_restrict (measurableSet_singleton _)

private theorem int_h (A : ConvexBody (E n)) (μ : Measure (U n)) [IsFiniteMeasure μ] :
    Integrable (h A) μ :=
  (Convex.continuous_innerSupportFun_sphere A).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

private theorem int_self (hn : 0 < n) (A : ConvexBody (E n)) :
    (∫ u, h A u ∂areaMeasure (n-1) A) = (n : ℝ) * volume.real (A : Set (E n)) := by
  have he := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure hn le_rfl A A
  rw [Nat.sub_self, mixedQuermassintegral_self, quermassintegralMixed_zero hn] at he
  rw [he, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
  rfl

private theorem dirac_integral (A : ConvexBody (E n)) (u : U n) :
    (∫ v, h A v ∂areaMeasure (n-1) A) =
      (∫ v, h A v ∂old A u) + (areaMeasure (n-1) A).real {u} * h A u := by
  have he : IsFiniteMeasure (areaMeasure (n-1) A {u} • Measure.dirac u) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  conv_lhs => rw [← old_add_new A u]
  rw [integral_add_measure (int_h _ _) (int_h _ _), integral_smul_measure,
    integral_dirac, smul_eq_mul]
  rfl

private theorem pos_dimension (u : U n) : 0 < n := by
  have hn : Nontrivial (E n) := ⟨u.val, 0, ne_zero_of_mem_unit_sphere u⟩
  simpa only [E, finrank_euclideanSpace_fin] using (Module.finrank_pos_iff (R := ℝ)).mpr hn

private theorem support_le (hi : (A : Set (E n)) ⊆ C) : h A ≤ h C :=
  fun _ => innerSupportFun_le_iff.mpr fun _ hx => C.inner_le_innerSupportFun _ (hi hx)

private theorem contact (hi : (A : Set (E n)) ⊆ C)
    (μ : Measure (U n)) [IsFiniteMeasure μ]
    (he : (∫ u, h C u ∂μ) ≤ ∫ u, h A u ∂μ) :
    h A =ᵐ[μ] h C := by
  have hh := integral_mono (int_h A μ) (int_h C μ) (support_le hi)
  have hz : (∫ u, (h C - h A) u ∂μ) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (int_h C μ) (int_h A μ), sub_eq_zero]
    exact le_antisymm he hh
  have ha := (integral_eq_zero_iff_of_nonneg (sub_nonneg.mpr (support_le hi))
    ((int_h C μ).sub (int_h A μ))).mp hz
  exact ha.mono fun _ hu => (sub_eq_zero.mp hu).symm

/-- The top-degree area measures agree on an open set of common
support values. The bodies need not contain the origin. -/
theorem areaMeasure_local (hn : 0 < n) {O : Set (U n)} (ho : IsOpen O)
    (he : EqOn (h A) (h B) O) :
    (areaMeasure (n-1) A).restrict O = (areaMeasure (n-1) B).restrict O := by
  cases n with
  | zero => omega
  | succ j =>
    rw [Nat.succ_sub_one, areaMeasure_eq_mixedSurfaceAreaMeasure,
      areaMeasure_eq_mixedSurfaceAreaMeasure]
    exact mixedArea_local_all ho fun _ => he

private theorem outer_face (hu : (A : Set (E n)) ∪ (B : Set (E n)) = (C : Set (E n)))
    (u : U n) (hlt : h A u < h C u) :
    areaMeasure (n-1) B {u} = areaMeasure (n-1) C {u} := by
  let O := {v | h A v < h C v}
  have ho : IsOpen O := isOpen_lt (Convex.continuous_innerSupportFun_sphere A)
    (Convex.continuous_innerSupportFun_sphere C)
  have he : EqOn (h B) (h C) O := by
    intro v hv
    have hs : (B : Set (E n)) ⊆ C := subset_union_right.trans_eq hu
    refine le_antisymm (support_le hs v) ?_
    obtain ⟨x,hx,hx'⟩ := C.exists_mem_inner_eq_innerSupportFun v.val
    have hx'' : x ∈ (A : Set (E n)) ∪ (B : Set (E n)) := hu.symm ▸ hx
    rcases hx'' with ha | hb
    · exact ((not_lt_of_ge (hx'.symm.trans_le (A.inner_le_innerSupportFun v.val ha))) hv).elim
    exact hx'.symm.trans_le (B.inner_le_innerSupportFun v.val hb)
  have hq := congrArg (fun μ : Measure (U n) => μ {u}) (areaMeasure_local (pos_dimension u) ho he)
  simpa only [Measure.restrict_apply (measurableSet_singleton _),
    inter_eq_self_of_subset_left (singleton_subset_iff.mpr (show u ∈ O from hlt))] using hq

private theorem flat_split (u : U n) (hs : (areaMeasure (n-1) F).support ⊆ {u,-u}) :
    areaMeasure (n-1) F = areaMeasure (n-1) F {u} • Measure.dirac u +
      areaMeasure (n-1) F {-u} • Measure.dirac (-u) := by
  have he : ∀ᵐ v ∂areaMeasure (n-1) F, v ∈ ({u} ∪ {-u} : Set (U n)) := by
    rw [singleton_union]
    exact (show ∀ᵐ v ∂areaMeasure (n-1) F, v ∈ (areaMeasure (n-1) F).support
      from Measure.support_mem_ae).mono fun _ hv => hs hv
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem he]
  rw [Measure.restrict_union (disjoint_singleton.mpr (ne_neg_of_mem_unit_sphere ℝ u))
    (measurableSet_singleton _), Measure.restrict_singleton, Measure.restrict_singleton]

private theorem cone_sum (u : U n)
    (hu : (A : Set (E n)) ∪ (B : Set (E n)) = (C : Set (E n)))
    (hi : (A : Set (E n)) ∩ (B : Set (E n)) = (F : Set (E n)))
    (hs : (areaMeasure (n-1) F).support ⊆ {u,-u})
    (ha : areaMeasure (n-1) A {u} = areaMeasure (n-1) F {u})
    (hb : areaMeasure (n-1) B {-u} = areaMeasure (n-1) F {-u})
    (ha' : h A u = h F u) (hb' : h B (-u) = h F (-u)) :
    (∫ v, h A v ∂old A u) + (∫ v, h B v ∂old B (-u)) = ∫ v, h C v ∂areaMeasure (n-1) C := by
  have hn := pos_dimension u
  have hv := measureReal_union_add_inter (μ := volume) B.isCompact.measurableSet
    A.isCompact.measure_lt_top.ne B.isCompact.measure_lt_top.ne
  rw [hu, hi] at hv
  have hi : (∫ v, h A v ∂areaMeasure (n-1) A) + (∫ v, h B v ∂areaMeasure (n-1) B) =
      (∫ v, h C v ∂areaMeasure (n-1) C) + (∫ v, h F v ∂areaMeasure (n-1) F) := by
    simp only [int_self hn, ← mul_add, hv]
  have hf (v : U n) : IsFiniteMeasure (areaMeasure (n-1) F {v} • Measure.dirac v) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  rw [dirac_integral A u, dirac_integral B (-u), ha', hb', flat_split u hs,
    integral_add_measure (int_h _ _) (int_h _ _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul, Measure.real, Measure.real,
    ha, hb] at hi
  linarith

private theorem old_split (u : U n)
    (hv : areaMeasure (n-1) A + areaMeasure (n-1) B =
      areaMeasure (n-1) C + areaMeasure (n-1) F)
    (hs : (areaMeasure (n-1) F).support ⊆ {u,-u})
    (ha : areaMeasure (n-1) A {u} = areaMeasure (n-1) F {u})
    (hb : areaMeasure (n-1) B {-u} = areaMeasure (n-1) F {-u}) :
    old A u + old B (-u) = areaMeasure (n-1) C := by
  apply (Measure.add_left_inj (areaMeasure (n-1) F) _ _).mp
  rw [← hv, flat_split u hs, ← ha, ← hb, add_add_add_comm, old_add_new, old_add_new]

private theorem contact_pair (u : U n)
    (hu : (A : Set (E n)) ∪ (B : Set (E n)) = (C : Set (E n)))
    (h₁ : old A u + old B (-u) = areaMeasure (n-1) C)
    (h₂ : (∫ v, h A v ∂old A u) + (∫ v, h B v ∂old B (-u)) = ∫ v, h C v ∂areaMeasure (n-1) C) :
    h A =ᵐ[old A u] h C ∧ h B =ᵐ[old B (-u)] h C := by
  have ha : (A : Set (E n)) ⊆ C := subset_union_left.trans_eq hu
  have hb : (B : Set (E n)) ⊆ C := subset_union_right.trans_eq hu
  rw [← h₁, integral_add_measure (int_h _ _) (int_h _ _)] at h₂
  have hA := integral_mono (int_h A (old A u)) (int_h C _) (support_le ha)
  have hB := integral_mono (int_h B (old B (-u))) (int_h C _) (support_le hb)
  exact ⟨contact ha _ (by linarith), contact hb _ (by linarith)⟩

/-- The inherited boundaries partition the surface area measure. The
two cut faces have equal mass. Each opposite face retains its mass. -/
theorem old_boundary (u : U n) (t : ℝ)
    (ha : (A : Set (E n)) = (C : Set (E n)) ∩ {x | ⟪x,u.val⟫ ≤ t})
    (hb : (B : Set (E n)) = (C : Set (E n)) ∩ {x | t ≤ ⟪x,u.val⟫})
    (hf : (F : Set (E n)) = (C : Set (E n)) ∩ {x | ⟪x,u.val⟫ = t})
    (ht : -h C (-u) < t) (ht' : t < h C u) :
    old A u + old B (-u) = areaMeasure (n-1) C ∧
    h A =ᵐ[old A u] h C ∧ h B =ᵐ[old B (-u)] h C ∧
    areaMeasure (n-1) A {u} = areaMeasure (n-1) F {u} ∧
    areaMeasure (n-1) B {-u} = areaMeasure (n-1) F {u} ∧
    areaMeasure (n-1) A {-u} = areaMeasure (n-1) C {-u} ∧
    areaMeasure (n-1) B {u} = areaMeasure (n-1) C {u} := by
  have hu : (A : Set (E n)) ∪ (B : Set (E n)) = (C : Set (E n)) := by
    rw [ha, hb, ← inter_union_distrib_left]
    exact inter_eq_self_of_subset_left fun x _ => le_total ⟪x,u.val⟫ t
  have hi : (A : Set (E n)) ∩ (B : Set (E n)) = (F : Set (E n)) := by
    rw [ha, hb, hf]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, le_antisymm h.1.2 h.2.2⟩,
      fun h => ⟨⟨h.1,h.2.le⟩,⟨h.1,h.2.ge⟩⟩⟩
  have hF : ∀ x ∈ F, ⟪x,u.val⟫ = t := by
    intro x hx
    exact (hf.subset hx).2
  have ha₁ : h A u ≤ t := innerSupportFun_le_iff.mpr fun _ hx => (ha.subset hx).2
  have hb₁ : h B (-u) ≤ -t := by
    apply innerSupportFun_le_iff.mpr
    intro x hx
    change ⟪x,-u.val⟫ ≤ -t
    rw [inner_neg_right]
    exact neg_le_neg (hb.subset hx).2
  have ha₂ : h A u = h F u := by
    obtain ⟨x,hx⟩ := F.nonempty
    exact le_antisymm (ha₁.trans ((hF x hx).symm.trans_le (F.inner_le_innerSupportFun _ hx)))
      (support_le (hi.symm.subset.trans inter_subset_left) u)
  have hb₂ : h B (-u) = h F (-u) := by
    obtain ⟨x,hx⟩ := F.nonempty
    have he : ⟪x,(-u).val⟫ = -t := by
      change ⟪x,-u.val⟫ = -t
      rw [inner_neg_right, hF x hx]
    exact le_antisymm (hb₁.trans (he.symm.trans_le (F.inner_le_innerSupportFun _ hx)))
      (support_le (hi.symm.subset.trans inter_subset_right) (-u))
  have hoB := outer_face hu u (ha₁.trans_lt ht')
  have hoA := outer_face ((union_comm _ _).trans hu) (-u) (hb₁.trans_lt (by linarith))
  have hv := valuation u t ha hb hf
  have hA : areaMeasure (n-1) A {u} = areaMeasure (n-1) F {u} := by
    have h₀ := congrArg (fun μ : Measure (U n) => μ {u}) hv
    simp only [add_apply, hoB] at h₀
    rw [add_comm (areaMeasure (n-1) C {u})] at h₀
    exact (ENNReal.add_left_inj (measure_ne_top _ _)).mp h₀
  have hB : areaMeasure (n-1) B {-u} = areaMeasure (n-1) F {-u} := by
    have h₀ := congrArg (fun μ : Measure (U n) => μ {-u}) hv
    simp only [add_apply, hoA] at h₀
    exact (ENNReal.add_right_inj (measure_ne_top _ _)).mp h₀
  obtain ⟨hs, he⟩ := flat_area u t hF
  have hsplit := old_split u hv hs hA hB
  have heq := contact_pair u hu hsplit (cone_sum u hu hi hs hA hB ha₂ hb₂)
  exact ⟨hsplit, heq.1, heq.2, hA, hB.trans he.symm, hoA, hoB⟩

end Dar.Cut
