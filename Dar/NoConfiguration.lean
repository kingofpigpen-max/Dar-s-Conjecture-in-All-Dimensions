module

public import Dar.ProjectedLevel
public import Dar.CutoffMap
public import Dar.LevelTransfer
public import Dar.GraphDegree

@[expose] public section

/-!
# The obstruction on the contact sphere

The two end degrees are supplied by connectedness and duality.
If there are intervening degrees, the regularization estimates are
used only there. On the horizontal sphere, a short tangent step makes
the open level acyclic. The graph argument forces a homotopic copy of
the cap map to have degree zero, contradicting oddness.
-/

open MeasureTheory Metric Set Filter Topology ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Configuration
open Competitor Difference Vanishing

variable {j r : ℕ} {w : ℝ} (A : Configuration w j r)
local notation "ΣA" => sphere (0 : A.S) 1

/-- The analytic estimates in the intervening degrees, for the given
minimizer and all choices of horizontal origin in its intersection. -/
def Estimates : Prop :=
  ∃ b : ℝ, 1 < b ∧ ∀ a : A.S, a.val ∈ interior (A.C : Set (E (j+1))) →
    ∃ P : Supports (U (j+1)), P.K = h (-a.val +ᵥ A.K) ∧ P.C = h (-a.val +ᵥ A.C) ∧
      Nonempty ((singular (U (j+1))).Regularization P (j+1) b)

private theorem constant_supports (a : A.S) (ha : a.val ∈ interior (A.C : Set (E (j+1)))) :
    ∃ P : Supports (U (j+1)), P.K = h (-a.val +ᵥ A.K) ∧ P.C = h (-a.val +ᵥ A.C) := by
  let X := -a.val +ᵥ A.K
  let Y := -a.val +ᵥ A.C
  have hl (Z : ConvexBody (E (j+1))) : TendstoUniformly (fun _ : ℕ => h Z) (h Z) atTop := by
    rw [Metric.tendstoUniformly_iff]
    exact fun ε hε => Eventually.of_forall fun z u => by simpa using hε
  exact ⟨⟨h X,h Y,fun _ => h X,fun _ => h Y,Convex.continuous_innerSupportFun_sphere X,
    Convex.continuous_innerSupportFun_sphere Y,fun u => (innerSupportFun_pos_iff
      (origin_inside ha)).mpr (ne_zero_of_mem_unit_sphere u),hl X,hl Y⟩,rfl,rfl⟩

theorem two_levels (hA : A.Affine) (hest : 4 ≤ j+1 → A.Estimates) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : A.S, ‖a‖ < 1 → a.val ∈ interior (A.C : Set (E (j+1))) →
    ∀ {lo hi : ℝ}, 0 < lo → lo < hi → hi < δ →
      IsOpen (A.openLevel a lo) ∧ (A.openLevel a lo).Nonempty ∧
      ∃ i : A.openLevel a hi ⊆ A.openLevel a lo, ∀ k, (singular _).induced k i = 0 := by
  obtain ⟨δ,hδ,hh⟩ := A.level_transfer_near hA
  by_cases hn : 4 ≤ j+1
  · obtain ⟨b,hb,h⟩ := hest hn
    refine ⟨min δ (cutoff j b),lt_min hδ (cutoff_pos (by omega) hb),?_⟩
    intro a ha ha' lo hi hl hg hs
    obtain ⟨P,hK,hC,hR⟩ := h a ha'
    exact hh a ha ha' P hK hC hl hg (lt_min_iff.mp hs).1
      (fun _ => ⟨b,hb,(lt_min_iff.mp hs).2,hR⟩)
  refine ⟨δ,hδ,?_⟩
  intro a ha ha' lo hi hl hg hs
  obtain ⟨P,hK,hC⟩ := A.constant_supports a ha'
  exact hh a ha ha' P hK hC hl hg hs (fun hn' => (hn hn').elim)

theorem mem_openLevel (a : A.S) (γ : ℝ) (u : ΣA) :
    u ∈ A.openLevel a γ ↔ 0 < A.height γ a u := by
  rw [height_eq,sub_pos]
  rfl

theorem closure_height (a : A.S) (γ : ℝ) :
    closure (A.openLevel a γ) ⊆ {u | 0 ≤ A.height γ a u} :=
  closure_minimal (fun u hu => ((A.mem_openLevel a γ u).mp hu).le)
    (isClosed_le continuous_const (continuous_gap _ _ _ _))

theorem cap_contradiction {a : A.S} {γ : ℝ}
    (ho : IsOpen (A.openLevel a γ)) (hne : (A.openLevel a γ).Nonempty)
    (ha : ∀ k, Subsingleton ((singular _).group k (A.openLevel a γ)))
    {p : Ioo (0 : ℝ) 1} {W : C(ΣA,A.S)} (ht : ∀ u : ΣA, ⟪u.val,W u⟫ = 0)
    (h : IndexTest (A.height γ a) (A.G p) W p.val)
    (hs : ∀ u, 0 ≤ A.height γ a u → 0 < A.height γ a (step W ht p.val u)) : False := by
  obtain ⟨H,hH,he,hf⟩ := h.global_map (continuous_gap _ _ _ _) ht
  have hm : MapsTo H (closure (A.openLevel a γ)) (A.openLevel a γ) := by
    intro u hu
    have hx := A.closure_height a γ hu
    rw [he u hx,A.mem_openLevel]
    exact hs u hx
  have hx : ∀ u, u ∉ A.openLevel a γ → H u ≠ u := fun u hu =>
    hf u (le_of_not_gt fun hpos => hu ((A.mem_openLevel a γ u).mpr hpos))
  have hd : 2 ≤ Module.finrank ℝ A.S := A.large.trans_eq A.rank.symm
  have hzero := degree_zero_of_acyclic hd ho hne ha H hm hx
  have heq := A.degree_odd p
  rw [hH.sphereDegree_eq,hzero] at heq
  exact (show ¬ Odd (0 : ℤ) by simp) heq

/-- The estimates are vacuous in dimension three. -/
theorem impossible (hA : A.Affine) (hest : 4 ≤ j+1 → A.Estimates) : False := by
  obtain ⟨δ,hδ,hlevels⟩ := A.two_levels hA hest
  obtain ⟨ρ,g,hr,hg,htest⟩ := A.level_test
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (lt_min hδ hg)
  obtain ⟨hd,hg'⟩ := lt_min_iff.mp hγ'
  obtain ⟨b,hb,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp A.contacts.inside)
  obtain ⟨a,ha,W,ht,d,hd',hw⟩ := A.choose_level hγ (lt_min zero_lt_one (lt_min hb hr))
  obtain ⟨ha₁,hbr⟩ := lt_min_iff.mp ha
  have hai : a.val ∈ interior (A.C : Set (E (j+1))) :=
    interior_maximal hball isOpen_ball (mem_ball_zero_iff.mpr (lt_min_iff.mp hbr).1)
  obtain ⟨s,hs,hstep,hstay⟩ := exists_step _ _ _ hγ a W ht hd' hw
  obtain ⟨p,hp,hpt⟩ := htest γ hγ hg'.le a (lt_min_iff.mp hbr).2.le W
    (fun u hu z hz => hd'.trans_le (hw u (by rw [hu,abs_zero]; exact hd'.le) z hz)) s hs
  have hpush := hstep p.val ⟨p.property.1,hp⟩
  obtain ⟨e,he,hhi⟩ := push_higher _ _ γ a W ht hpush
  obtain ⟨hi,hi₁,hi₂⟩ := exists_between (lt_min hd (lt_add_of_pos_right γ he))
  obtain ⟨hδ',he'⟩ := lt_min_iff.mp hi₂
  obtain ⟨ho,hne,i,hzero⟩ := hlevels a ha₁ hai hγ hi₁ hδ'
  apply A.cap_contradiction ho hne _ ht hpt hpush
  refine acyclic_of_step i hzero p.property.1 (step W ht) (continuous_step W ht) (step_zero W ht) ?_ ?_
  · intro t ht' u hu
    apply (A.mem_openLevel a γ _).mpr
    exact hstay t ⟨ht'.1,ht'.2.trans hp⟩ u ((A.mem_openLevel a γ u).mp hu)
  intro u hu
  apply (A.mem_openLevel a hi _).mpr
  exact hhi hi ⟨hi₁,he'⟩ u ((A.mem_openLevel a γ u).mp hu).le

end Dar.Configuration
