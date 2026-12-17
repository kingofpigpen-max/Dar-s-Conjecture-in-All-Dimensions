module

public import Dar.IntersectionDomain
public import Dar.LocalComparison

@[expose] public section

/-!
# Choice of two nearby support levels

The higher level is fixed before the test form is chosen. Compactness
then allows a small parallel expansion. Its radius can tend to zero
with both the test form and the higher level held fixed.
-/

open MeasureTheory Set ConvexBody Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Intersection
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β : ℝ} {x y z o : E n} {u v : U n}

variable {k m : ℕ} {a δ ε : ℝ} {S : Set (U n)}

noncomputable def shiftedGap (K C : ConvexBody (E n)) (o : E n) (a r : ℝ) :=
  Smoothing.gap (-o +ᵥ (C+r • unitBall n)) (a⁻¹ • (-o +ᵥ K))

theorem shiftedGap_formula (ha : 0 < a) (hr : 0 < r) (u : U n) :
    a * shiftedGap K C o a r u = gap K C o a u - a*r := by
  unfold shiftedGap Smoothing.gap gap h
  rw [innerSupportFun_smul (inv_nonneg.mpr ha.le),innerSupportFun_vadd,
    innerSupportFun_vadd,innerSupportFun_add,innerSupportFun_smul hr.le,innerSupportFun_unitBall,
    mem_sphere_zero_iff_norm.mp u.property,innerSupportFun_vadd]
  field_simp
  ring

theorem shiftedGap_continuous (K C : ConvexBody (E n)) (o : E n) (a r : ℝ) :
    Continuous (shiftedGap K C o a r) :=
  (Convex.continuous_innerSupportFun_sphere _).sub (Convex.continuous_innerSupportFun_sphere _)

theorem shiftedGap_domain (ha : 0 < a) (hr : 0 < r) (hp : 0 < shiftedGap K C o a r u) :
    u ∈ domain K C o a := by
  have h := mul_pos ha hp
  rw [shiftedGap_formula ha hr] at h
  exact (mul_pos ha hr).trans (sub_pos.mp h)

theorem shiftedGap_upper (ho : o ∈ interior (C : Set (E n))) (ha : 0 < a)
    (hβ : β < a) (hr : 0 < r) (u : U n) :
    shiftedGap K C o a r u ≤ a⁻¹ * gap K C o β u := by
  rw [le_inv_mul_iff₀ ha,shiftedGap_formula ha hr]
  exact (sub_le_self _ (mul_pos ha hr).le).trans (gap_decreases ho hβ u).le

private theorem gap_near (hS : IsCompact S) (hs : S ⊆ domain K C o β)
    (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝[>] β, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ u ∈ S, gap K C o β u < (1+δ)*(gap K C o a u - a*r) := by
  let W := {p : (ℝ × ℝ) × U n | gap K C o β p.2 <
    (1+δ)*(gap K C o p.1.1 p.2 - p.1.1*p.1.2)}
  have ho : IsOpen W := by
    apply isOpen_lt ((continuous_gap K C o β).comp continuous_snd)
    have hc : Continuous (h (-o +ᵥ C)) := Convex.continuous_innerSupportFun_sphere _
    have hk : Continuous (h (-o +ᵥ K)) := Convex.continuous_innerSupportFun_sphere _
    unfold gap
    fun_prop
  have hw : ({(β,0)} : Set (ℝ × ℝ)) ×ˢ S ⊆ W := by
    rintro ⟨p,u⟩ ⟨hp,hu⟩
    obtain rfl : p = (β,0) := hp
    change gap K C o β u < (1+δ)*(gap K C o β u - β*0)
    rw [mul_zero,sub_zero]
    exact lt_mul_of_one_lt_left (hs hu) (lt_add_of_pos_right _ hδ)
  obtain ⟨V,T,hV,_,hv,ht,hvt⟩ := generalized_tube_lemma isCompact_singleton hS ho hw
  have hv' := hV.mem_nhds (hv (mem_singleton (β,(0:ℝ))))
  rw [nhds_prod_eq] at hv'
  obtain ⟨A,hA,B,hB,hsub⟩ := mem_prod_iff.mp hv'
  filter_upwards [mem_nhdsWithin_of_mem_nhds hA] with a ha
  filter_upwards [mem_nhdsWithin_of_mem_nhds hB] with r hr
  intro u hu
  exact hvt (show ((a,r),u) ∈ V ×ˢ T from ⟨hsub ⟨ha,hr⟩,ht hu⟩)

theorem choose_levels (hS : IsCompact S) (hs : S ⊆ domain K C o β)
    (hβ : 1 ≤ β) (hε : 0 < ε) (k m : ℕ) :
    ∃ δ a : ℝ, 0 < δ ∧ β < a ∧ (1+δ)^(k+1)*a^m*(1+δ) ≤ β^m+ε ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u ∈ S, 0 < shiftedGap K C o a r u ∧
        gap K C o β u ≤ ((1+δ)*a) * shiftedGap K C o a r u := by
  have hd : Tendsto (fun d : ℝ => (1+d)^(k+1)*β^m*(1+d)) (𝓝[>] 0) (𝓝 (β^m)) := by
    simpa using (show Continuous (fun d : ℝ => (1+d)^(k+1)*β^m*(1+d)) by
      fun_prop).continuousWithinAt (s:=Ioi 0) (x:=0) |>.tendsto
  have hd0 : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hlo⟩ := (hd0.and
    (hd.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)))).exists
  change 0 < δ at hδ
  have hc : Continuous (fun a : ℝ => (1+δ)^(k+1)*a^m*(1+δ)) := by fun_prop
  have hh := hc.continuousWithinAt (s:=Ioi β) (x:=β) |>.tendsto
  have ha0 : ∀ᶠ a in 𝓝[>] β, β < a := self_mem_nhdsWithin
  obtain ⟨a,ha,hb,hg⟩ := (ha0.and
    ((hh.eventually (gt_mem_nhds hlo)).and (gap_near hS hs hδ))).exists
  change β < a at ha
  have hpa : 0 < a := lt_trans (lt_of_lt_of_le zero_lt_one hβ) ha
  refine ⟨δ,a,hδ,ha,le_of_lt hb,?_⟩
  filter_upwards [self_mem_nhdsWithin,hg] with r hr h
  intro u hu
  have hh' := h u hu
  rw [← shiftedGap_formula hpa hr,← mul_assoc] at hh'
  exact ⟨pos_of_mul_pos_right (lt_trans (hs hu) hh') (by positivity),hh'.le⟩

end Dar.Boundary.Intersection
