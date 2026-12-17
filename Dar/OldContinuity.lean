module

public import Dar.OldBoundary
public import Dar.Quantile

@[expose] public section

/-!
# Weak continuity of the inherited boundary measures

The new face can have positive area. Near any given direction a
single continuous cutoff equals one on the nearby directions and
zero on their opposites. Integrating the two parts of a test function
against the complementary caps removes both new atoms.
-/

open MeasureTheory Set Filter ConvexBody
open scoped Topology Pointwise RealInnerProductSpace

namespace Dar.Cut
open Competitor

variable {n : ℕ} {C A B : ConvexBody (E n)}

private theorem section_exists (u : U n) (t : ℝ)
    (ha : (A : Set (E n)) = (C : Set (E n)) ∩ {x | ⟪x,u.val⟫ ≤ t})
    (hb : (B : Set (E n)) = (C : Set (E n)) ∩ {x | t ≤ ⟪x,u.val⟫}) :
    ∃ F : ConvexBody (E n), (F : Set (E n)) = (C : Set (E n)) ∩ {x | ⟪x,u.val⟫ = t} := by
  have hi : (A : Set (E n)) ∩ (B : Set (E n)) = (C : Set (E n)) ∩ {x | ⟪x,u.val⟫ = t} := by
    rw [ha, hb]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, le_antisymm h.1.2 h.2.2⟩,
      fun h => ⟨⟨h.1,h.2.le⟩,⟨h.1,h.2.ge⟩⟩⟩
  have hn : ((A : Set (E n)) ∩ (B : Set (E n))).Nonempty := by
    obtain ⟨a,h₁⟩ := A.nonempty
    obtain ⟨b,h₂⟩ := B.nonempty
    have hc : Continuous (fun x : E n => ⟪x,u.val⟫) := continuous_id.inner continuous_const
    obtain ⟨x,hx,he⟩ := C.convex.isPreconnected.intermediate_value (ha.subset h₁).1
      (hb.subset h₂).1 hc.continuousOn (show t ∈ Icc ⟪a,u.val⟫ ⟪b,u.val⟫ from
        ⟨(ha.subset h₁).2,(hb.subset h₂).2⟩)
    exact ⟨x,hi.symm.subset ⟨hx,he⟩⟩
  exact ⟨⟨_, A.convex.inter B.convex, A.isCompact.inter B.isCompact, hn⟩, hi⟩

/-- The lower cap is the upper cap in the opposite direction with
the complementary fraction. -/
theorem coe_lower_cap (hC : (interior (C : Set (E n))).Nonempty)
    (u : U n) (p : Ioo (0 : ℝ) 1) :
    (capBody hC (-u) ⟨1 - p.val, Ioo.one_sub_mem p.property⟩ : Set (E n)) =
      (C : Set (E n)) ∩ {x | ⟪x,u.val⟫ ≤ capHeight hC u p} := by
  rw [coe_capBody, capHeight_neg]
  ext x
  simp [capSet, show (-u).val = -u.val from rfl, inner_neg_right]

/-- Inherited area measures for a pair of complementary volume fractions. -/
theorem old_cap (hC : (interior (C : Set (E n))).Nonempty)
    (u : U n) (p : Ioo (0 : ℝ) 1) :
    let A := capBody hC (-u) ⟨1 - p.val, Ioo.one_sub_mem p.property⟩
    let B := capBody hC u p
    old A u + old B (-u) = areaMeasure (n-1) C ∧
    h A =ᵐ[old A u] h C ∧ h B =ᵐ[old B (-u)] h C ∧
    areaMeasure (n-1) A {u} = areaMeasure (n-1) B {-u} ∧
    areaMeasure (n-1) A {-u} = areaMeasure (n-1) C {-u} ∧
    areaMeasure (n-1) B {u} = areaMeasure (n-1) C {u} := by
  have ha := coe_lower_cap hC u p
  have hb : (capBody hC u p : Set (E n)) =
      (C : Set (E n)) ∩ {x | capHeight hC u p ≤ ⟪x,u.val⟫} := rfl
  obtain ⟨F,hf⟩ := section_exists u _ ha hb
  obtain ⟨ht,ht'⟩ := capHeight_bounds hC u p
  obtain ⟨hs,h₁,h₂,h₃,h₄,h₅⟩ := old_boundary u _ ha hb hf ht ht'
  exact ⟨hs,h₁,h₂,h₃.trans h₄.symm,h₅⟩

theorem old_cap_le (hC : (interior (C : Set (E n))).Nonempty)
    (u : U n) (p : Ioo (0 : ℝ) 1) :
    old (capBody hC u p) (-u) ≤ areaMeasure (n-1) C :=
  (Measure.le_add_left le_rfl).trans_eq (old_cap hC u p).1

private theorem int_test (μ : Measure (U n)) [IsFiniteMeasure μ]
    {f : U n → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

private theorem cutoff_zero (A : ConvexBody (E n)) (u : U n)
    {f : U n → ℝ} (hf : Continuous f) (hz : f u = 0) :
    (∫ v, f v ∂areaMeasure (n-1) A) = ∫ v, f v ∂old A u := by
  have : IsFiniteMeasure (areaMeasure (n-1) A {u} • Measure.dirac u) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  conv_lhs => rw [← old_add_new A u]
  rw [integral_add_measure (int_test _ hf) (int_test _ hf), integral_smul_measure,
    integral_dirac, hz, smul_zero, add_zero]

private theorem cutoff_split (u : U n)
    (hs : old A u + old B (-u) = areaMeasure (n-1) C)
    {f g : U n → ℝ} (hf : Continuous f) (hg : Continuous g) (hp : g u = 1) (hm : g (-u) = 0) :
    (∫ v, f v ∂old B (-u)) =
      (∫ v, g v * f v ∂areaMeasure (n-1) B) +
      (∫ v, (1 - g v) * f v ∂areaMeasure (n-1) C) -
      (∫ v, (1 - g v) * f v ∂areaMeasure (n-1) A) := by
  have h₁ : Continuous (fun v => g v * f v) := hg.mul hf
  have h₂ : Continuous (fun v => (1 - g v) * f v) := (continuous_const.sub hg).mul hf
  rw [cutoff_zero B (-u) h₁ (by simp [hm]), cutoff_zero A u h₂ (by simp [hp]),
    ← hs, integral_add_measure (int_test _ h₂) (int_test _ h₂)]
  have he : (∫ v, g v * f v ∂old B (-u)) + (∫ v, (1-g v) * f v ∂old B (-u)) =
      ∫ v, f v ∂old B (-u) := by
    rw [← integral_add (int_test _ h₁) (int_test _ h₂)]
    apply integral_congr_ae
    exact Eventually.of_forall fun v => by ring
  linarith

/-- Weak continuity under simultaneous variation of direction and volume fraction. -/
theorem continuous_old_cap (hC : (interior (C : Set (E n))).Nonempty)
    (f : U n → ℝ) (hf : Continuous f) :
    Continuous (fun z : U n × Ioo (0 : ℝ) 1 =>
      ∫ v, f v ∂old (capBody hC z.1 z.2) (-z.1)) := by
  let d : U n × Ioo (0 : ℝ) 1 → U n × Ioo (0 : ℝ) 1 :=
    fun z => (-z.1, ⟨1 - z.2.val, Ioo.one_sub_mem z.2.property⟩)
  have hd : Continuous d := by
    unfold d
    exact continuous_fst.neg.prodMk ((continuous_const.sub
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have ha := (continuous_capBody hC).comp hd
  apply continuous_iff_continuousAt.mpr
  intro z
  let g := fun v : U n => max 0 (min 1 (⟪z.1.val,v.val⟫ + 1/2))
  have hg : Continuous g := by unfold g; fun_prop
  let f₁ : C(U n, ℝ) := ⟨fun v => g v * f v, hg.mul hf⟩
  let f₂ : C(U n, ℝ) := ⟨fun v => (1 - g v) * f v, (continuous_const.sub hg).mul hf⟩
  have hc := (((continuous_integral_areaMeasure (n-1) f₁).comp (continuous_capBody hC)).add
    (continuous_const (y := ∫ v, f₂ v ∂areaMeasure (n-1) C))).sub
      ((continuous_integral_areaMeasure (n-1) f₂).comp ha)
  apply hc.continuousAt.congr_of_eventuallyEq
  have hs : ∀ᶠ y : U n × Ioo (0 : ℝ) 1 in 𝓝 z, 1/2 < ⟪z.1.val,y.1.val⟫ := by
    have hcont : Continuous (fun y : U n × Ioo (0 : ℝ) 1 => ⟪z.1.val,y.1.val⟫) :=
      continuous_const.inner (continuous_subtype_val.comp continuous_fst)
    apply continuousAt_const.eventually_lt hcont.continuousAt
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp z.1.property]
    norm_num
  filter_upwards [hs] with y hy
  have hp : g y.1 = 1 := by
    unfold g
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hm : g (-y.1) = 0 := by
    unfold g
    rw [show (-y.1).val = -y.1.val from rfl, inner_neg_right,
      max_eq_left (min_le_of_right_le (by linarith))]
  exact cutoff_split y.1 (old_cap hC y.1 y.2).1 hf hg hp hm

end Dar.Cut
