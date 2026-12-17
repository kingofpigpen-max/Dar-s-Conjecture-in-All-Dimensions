module

public import Dar.CapSupportBound

@[expose] public section

/-!
# Limiting normals of caps with bounded mass ratio

When the first inherited mass is bounded by a multiple of cap volume,
its moment is negligible compared with the area of the cutting section.
The complementary moment, divided by this area, converges to the limiting
normal. Testing it on the second summand detects a contact direction.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped RealInnerProductSpace

namespace Dar.Cut
open Competitor

variable {n : ℕ} {K L C : ConvexBody (E n)} {P : Bodies n}
variable {μ ν : Measure (U n)} {u : U n} {pos : Position P K L C}

/-- Every plane at a prescribed volume fraction meets the body. -/
theorem section_point (hC : (interior (C : Set (E n))).Nonempty) (u : U n)
    (p : Ioo (0 : ℝ) 1) :
    ∃ c ∈ C, ⟪c,u.val⟫ = capHeight hC u p := by
  obtain ⟨c,hc,he⟩ := (capBody hC u p).exists_mem_inner_eq_innerSupportFun (-u).val
  change ⟪c,(-u).val⟫ = h (capBody hC u p) (-u) at he
  rw [h_capBody_neg,show (-u).val = -u.val from rfl,inner_neg_right,neg_inj] at he
  exact ⟨c,hc.1,he⟩

variable {v : ℕ → U n} {p : ℕ → Ioo (0 : ℝ) 1} {D : ℝ}

/-- The first moment divided by section area tends to zero. -/
theorem tendsto_moment_div_faceMass (hn : 2 ≤ n) (hc : Contacts K L C μ ν)
    (A : ∀ i, CutPiece pos (v i) (p i)) (hu : Tendsto v atTop (𝓝 u))
    (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0))
    (hq : ∀ᶠ i in atTop, mass μ (A i) ≤ D*(p i).val) :
    Tendsto (fun i => (faceMass ⟨0,pos.inside⟩ (v i) (p i))⁻¹ •
      V ⟨0,pos.inside⟩ μ (v i) (p i)) atTop (𝓝 0) := by
  have ht := (tendsto_div_faceMass hn pos hu hp).const_mul D
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hq] with i hi
  have hm := faceMass_pos hn pos (v i) (p i)
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hm).le,← div_eq_inv_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((norm_V_le_mass (by omega) hc (A i)).trans hi) hm.le

/-- The limiting direction belongs to the complementary contact span
and exposes the second summand at the support height of the overlap. -/
theorem direction_of_mass (hn : 2 ≤ n) (hc : Contacts K L C μ ν)
    (A : ∀ i, CutPiece pos (v i) (p i)) (hu : Tendsto v atTop (𝓝 u))
    (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0))
    (hq : ∀ᶠ i in atTop, mass μ (A i) ≤ D*(p i).val) :
    u.val ∈ Submodule.span ℝ (Subtype.val '' ν.support) ∧ h L u = h C u := by
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  have hzero (w : U n) : 0 ≤ h C w := by
    have h₀ := C.inner_le_innerSupportFun w.val (interior_subset pos.inside)
    rwa [inner_zero_left] at h₀
  choose c hc₀ hc₁ using fun i => section_point hC (v i) (p i)
  have hb (i : ℕ) := cap_support_bounds hn hc (A i) hzero (hc₀ i) (hc₁ i)
  let M (i : ℕ) := faceMass hC (v i) (p i)
  let w (i : ℕ) := M i • (v i).val - V hC μ (v i) (p i)
  have hm (i : ℕ) : 0 < M i := faceMass_pos hn pos _ _
  have hw : Tendsto (fun i => (M i)⁻¹ • w i) atTop (𝓝 u.val) := by
    have ht := ((continuous_subtype_val.tendsto u).comp hu).sub
      (tendsto_moment_div_faceMass hn hc A hu hp hq)
    rw [sub_zero] at ht
    refine ht.congr fun i => ?_
    unfold w
    rw [smul_sub,inv_smul_smul₀ (hm i).ne']
    rfl
  constructor
  · let S := Submodule.span ℝ (Subtype.val '' ν.support)
    exact S.isClosed_of_finiteDimensional.mem_of_tendsto hw
      (Eventually.of_forall fun i => S.smul_mem _ (hb i).mem)
  refine le_antisymm (innerSupportFun_le_iff.mpr ?_) (innerSupportFun_le_iff.mpr ?_)
  · intro x hx
    have ht := ((tendsto_div_faceMass hn pos hu hp).const_mul (n:ℝ)).add
      (tendsto_capHeight_zero hC hu hp)
    rw [mul_zero,zero_add] at ht
    refine le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := x)).inner hw) ht ?_
    intro i
    have hi := (L.inner_le_innerSupportFun (w i) hx).trans (hb i).right
    change ⟪x,(M i)⁻¹ • w i⟫ ≤ (n:ℝ) * ((p i).val / M i) + capHeight hC (v i) (p i)
    rw [real_inner_smul_right,← div_eq_inv_mul,div_le_iff₀ (hm i),add_mul,mul_assoc,
      div_mul_cancel₀ _ (hm i).ne',mul_comm (capHeight _ _ _)]
    exact hi
  · exact fun x hx => L.inner_le_innerSupportFun _ (pos.inter.subset hx).2

end Dar.Cut
