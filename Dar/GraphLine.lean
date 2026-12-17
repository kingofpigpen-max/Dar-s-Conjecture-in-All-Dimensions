module

public import Dar.GraphTriples

@[expose] public section

/-!
# Rational subdivisions inside an open parameter domain

Extend the segment in both directions. Any two points of the shorter
segment can then be compared with the same positive coefficient.
-/

open Set Filter Topology

namespace Dar.Boundary.Chart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def along (p : V × V) (t : ℝ) := (1-t) • p.1 + t • p.2

@[simp] theorem along_zero (p : V × V) : along p 0 = p.1 := by simp [along]
@[simp] theorem along_one (p : V × V) : along p 1 = p.2 := by simp [along]

theorem along_combo (p : V × V) {a b : ℝ} (hab : a+b=1) (x y : ℝ) :
    along p (a*x+b*y) = a • along p x + b • along p y := by
  rw [show b = 1-a by linarith]
  unfold along
  module

theorem along_mid (p : V × V) (x h : ℚ) :
    along p x = midpoint ℝ (along p ((x-h:ℚ):ℝ)) (along p ((x+h:ℚ):ℝ)) := by
  rw [midpoint_eq_smul_add,invOf_eq_inv,smul_add,← along_combo p (by norm_num)]
  congr 1
  push_cast
  ring

theorem along_step (p : V × V) (x h ρ : ℚ) (hρ : 0 < ρ) :
    along p ((x-h:ℚ):ℝ) = (1-h/(ρ:ℝ)) • along p x + (h/(ρ:ℝ)) • along p ((x-ρ:ℚ):ℝ) ∧
    along p ((x+h:ℚ):ℝ) = (1-h/(ρ:ℝ)) • along p x + (h/(ρ:ℝ)) • along p ((x+ρ:ℚ):ℝ) := by
  have hr : (0:ℝ) < ρ := by exact_mod_cast hρ
  constructor <;> rw [← along_combo p (sub_add_cancel _ _)] <;> congr 1 <;>
    push_cast <;> field_simp <;> ring

theorem along_extend {O : Set V} (ho : IsOpen O) (hc : Convex ℝ O)
    {p : V × V} (hx : p.1 ∈ O) (hy : p.2 ∈ O) :
    ∃ ρ : ℚ, 0 < ρ ∧ ∀ t ∈ Icc (-2*(ρ:ℝ)) (1+2*(ρ:ℝ)), along p t ∈ O := by
  have ha : ∀ᶠ t : ℝ in 𝓝 0, along p (-2*t) ∈ O := by
    apply (show Continuous (fun t : ℝ => along p (-2*t)) from by unfold along; fun_prop).continuousAt.eventually
    exact ho.eventually_mem (by simpa)
  have hb : ∀ᶠ t : ℝ in 𝓝 0, along p (1+2*t) ∈ O := by
    apply (show Continuous (fun t : ℝ => along p (1+2*t)) from by unfold along; fun_prop).continuousAt.eventually
    exact ho.eventually_mem (by simpa)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (ha.and hb)
  obtain ⟨ρ,hρ,hρ'⟩ := exists_rat_btwn hε
  have h : along p (-2*(ρ:ℝ)) ∈ O ∧ along p (1+2*(ρ:ℝ)) ∈ O :=
    he (show (ρ:ℝ) ∈ Metric.ball 0 ε by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hρ]
      exact hρ')
  have hv : Convex ℝ (along p ⁻¹' O) := by
    intro a ha b hb s t hs ht he
    change along p (s*a+t*b) ∈ O
    rw [along_combo p he]
    exact hc ha hb hs ht he
  exact ⟨ρ,by exact_mod_cast hρ,fun _ ht => hv.ordConnected.out h.1 h.2 ht⟩

theorem along_coefficient {p : V × V} {O : Set V} {ρ : ℚ} (hρ : 0 < ρ)
    (hs : ∀ t ∈ Icc (-2*(ρ:ℝ)) (1+2*(ρ:ℝ)), along p t ∈ O) :
    ∃ c ∈ Ioo (0:ℝ) 1, ∀ x ∈ Sections.Contact.extended ρ,
      ∀ y ∈ Sections.Contact.extended ρ, ∃ z ∈ O, along p y = c • along p x + (1-c) • z := by
  have hr : (0:ℝ) < ρ := by exact_mod_cast hρ
  let c := (ρ:ℝ)/(1+3*ρ)
  have hc : c ∈ Ioo (0:ℝ) 1 :=
    ⟨by unfold c; positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  have he : c * (1+3*ρ) = ρ := div_mul_cancel₀ _ (by positivity)
  have hf (x : ℚ) (hx : x ∈ Sections.Contact.extended ρ) :
      -(ρ:ℝ) ≤ x ∧ (x:ℝ) ≤ 1+ρ := by
    unfold Sections.Contact.extended at hx
    exact_mod_cast hx
  refine ⟨c,hc,?_⟩
  intro x hx y hy
  have hx' := hf x hx
  have hy' := hf y hy
  have hpos := sub_pos.mpr hc.2
  let t := ((y:ℝ)-c*x)/(1-c)
  have ht : t ∈ Icc (-2*(ρ:ℝ)) (1+2*(ρ:ℝ)) := by
    constructor
    · apply (le_div_iff₀ hpos).mpr
      linarith [mul_le_mul_of_nonneg_left hx'.2 hc.1.le]
    · apply (div_le_iff₀ hpos).mpr
      linarith [mul_le_mul_of_nonneg_left hx'.1 hc.1.le]
  refine ⟨_,hs t ht,?_⟩
  rw [← along_combo p (add_sub_cancel _ _)]
  congr 1
  unfold t
  field_simp
  ring

end Dar.Boundary.Chart
