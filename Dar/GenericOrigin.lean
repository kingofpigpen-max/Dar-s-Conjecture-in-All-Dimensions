module

public import Dar.Competitor
public import Mathlib.Analysis.Convex.Measure
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Exceptional displacements of supporting faces

Write D = P + Q. For each pair of support points x and y with common
unit normal, use a small Macbeath region centered at z = x + y in a
thickening of D. Intersecting regions control the displacement x − y
by the two crossed sums. A disjoint subfamily then bounds the volume
of all displacements by a fixed multiple of the volume of a shrinking
neighborhood of the boundary of D.
-/

open Metric Filter MeasureTheory Set ConvexBody Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar

namespace GenericOrigin

/-- A maximal disjoint family meets every member of the original family. -/
private theorem packing {ι V : Type*} [TopologicalSpace V] [TopologicalSpace.SeparableSpace V]
    (F : ι → Set V) (ho : ∀ i, IsOpen (F i)) (hn : ∀ i, (F i).Nonempty) :
    ∃ I : Set ι, I.Countable ∧ I.PairwiseDisjoint F ∧
      ∀ i, ∃ j ∈ I, (F i ∩ F j).Nonempty := by
  obtain ⟨I,hI,hmax⟩ := zorn_subset {J : Set ι | J.PairwiseDisjoint F} (by
    intro c hc hchain
    refine ⟨⋃₀ c,?_,fun s hs => subset_sUnion_of_mem hs⟩
    rintro i hi j hj hij
    obtain ⟨A,hA,hi⟩ := mem_sUnion.mp hi
    obtain ⟨B,hB,hj⟩ := mem_sUnion.mp hj
    obtain ⟨C,hC,hAC,hBC⟩ := hchain.directedOn A hA B hB
    exact (show C.PairwiseDisjoint F from hc hC) (hAC hi) (hBC hj) hij)
  change I.PairwiseDisjoint F at hI
  refine ⟨I,hI.countable_of_isOpen (fun i _ => ho i) (fun i _ => hn i),hI,?_⟩
  intro i
  by_contra! h
  have hd (j) (hj : j ∈ I) : Disjoint (F i) (F j) := by
    by_contra he
    exact (show (F i ∩ F j).Nonempty from not_disjoint_iff.mp he).ne_empty (h j hj)
  have hi : i ∈ I := hmax (hI.insert (fun j hj _ => hd j hj)) (subset_insert _ _) (mem_insert _ _)
  exact (hn i).ne_empty ((inter_self _).symm.trans (h i hi))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One third of the symmetric part of B about z. -/
private def patch (B : Set V) (z : V) : Set V :=
  {v | z + (3:ℝ) • (v-z) ∈ B ∧ z - (3:ℝ) • (v-z) ∈ B}

private theorem patch_open {B : Set V} (ho : IsOpen B) (z : V) : IsOpen (patch B z) :=
  (ho.preimage (show Continuous (fun v => z + (3:ℝ) • (v-z)) by fun_prop)).inter
    (ho.preimage (show Continuous (fun v => z - (3:ℝ) • (v-z)) by fun_prop))

private theorem patch_nonempty {B : Set V} {z : V} (hz : z ∈ B) : (patch B z).Nonempty :=
  ⟨z,by simp [patch,hz]⟩

/-- The crossed sums show that meeting patches force the difference
to lie in a translated ninefold dilate of either patch. -/
private theorem crossed {B : Set V} (hc : Convex ℝ B) {x y x' y' : V}
    (h₁ : x + y' ∈ B) (h₂ : x' + y ∈ B)
    (hi : (patch B (x+y) ∩ patch B (x'+y')).Nonempty) :
    x-y ∈ (x'-y' - (9:ℝ) • (x'+y')) +ᵥ (9:ℝ) • patch B (x'+y') := by
  obtain ⟨v,hv,hw⟩ := hi
  have h : (2:ℝ) • (x'+y') - (x+y) ∈ B := by
    convert hc hv.1 hw.2 (a := (1/2:ℝ)) (b := (1/2:ℝ)) (by norm_num)
      (by norm_num) (by norm_num) using 1
    module
  let w := x'+y' + (1/9:ℝ) • ((x-y)-(x'-y'))
  have hw' : w ∈ patch B (x'+y') := by
    constructor
    · convert hc h₁ h (a := (2/3:ℝ)) (b := (1/3:ℝ)) (by norm_num)
        (by norm_num) (by norm_num) using 1
      dsimp [w]
      module
    · convert hc h₂ h (a := (2/3:ℝ)) (b := (1/3:ℝ)) (by norm_num)
        (by norm_num) (by norm_num) using 1
      dsimp [w]
      module
  refine mem_vadd_set.mpr ⟨(9:ℝ) • w,mem_smul_set.mpr ⟨w,hw',rfl⟩,?_⟩
  rw [vadd_eq_add]
  dsimp [w]
  module

/-- Every patch lies within the same thickness of the boundary as was
used to thicken D. The outward displacement of length t/2 already
crosses its supporting plane. -/
private theorem collar {D : Set V} (hc : Convex ℝ D) {t : ℝ} (ht : 0 < t)
    {z u : V} (hu : ‖u‖ = 1) (hs : ∀ x ∈ D, ⟪x,u⟫ ≤ ⟪z,u⟫) :
    patch (thickening t D) z ⊆ cthickening t (frontier D) := by
  intro v hv
  have hB := hc.thickening t
  have hnear : v ∈ thickening t D := by
    convert hB hv.1 hv.2 (a := (2/3:ℝ)) (b := (1/3:ℝ)) (by norm_num)
      (by norm_num) (by norm_num) using 1
    module
  obtain ⟨x,hx,hxv⟩ := mem_thickening_iff.mp hnear
  obtain ⟨y,hy,hyv⟩ := mem_thickening_iff.mp hv.2
  have haway : v + (t/2) • u ∈ Dᶜ := by
    intro hm
    have hi := hs _ hm
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one] at hi
    rw [dist_eq_norm] at hyv
    have hb := real_inner_le_norm (z - (3:ℝ) • (v-z) - y) u
    rw [hu,mul_one,inner_sub_left,inner_sub_left,real_inner_smul_left,inner_sub_left] at hb
    linarith [hs y hy]
  have hdist : v + (t/2) • u ∈ ball v t := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,
      Real.norm_of_nonneg (half_pos ht).le]
    exact half_lt_self ht
  have hcover : ball v t ⊆ closure D ∪ closure Dᶜ := by
    intro a _
    exact (em (a ∈ D)).imp (fun h => subset_closure h) (fun h => subset_closure h)
  obtain ⟨p,hp,hf⟩ := isPreconnected_closed_iff.mp (convex_ball v t).isPreconnected
    (closure D) (closure Dᶜ) isClosed_closure isClosed_closure hcover
    ⟨x,mem_ball.mpr ((dist_comm _ _).trans_lt hxv),subset_closure hx⟩
    ⟨_,hdist,subset_closure haway⟩
  rw [frontier_eq_closure_inter_closure]
  exact thickening_subset_cthickening _ _ (mem_thickening_iff.mpr
    ⟨p,hf,(dist_comm _ _).trans_lt (mem_ball.mp hp)⟩)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The covering estimate for an arbitrary family of pairs whose
crossed sums lie in D and whose diagonal sums admit supporting planes. -/
private theorem estimate {D s : Set V} (hc : Convex ℝ D) (x y : s → V)
    (he : ∀ i : s, i.val = x i - y i) (hm : ∀ i j, x i + y j ∈ D)
    (hs : ∀ i, ∃ u : V, ‖u‖ = 1 ∧ ∀ z ∈ D, ⟪z,u⟫ ≤ ⟪x i + y i,u⟫)
    {t : ℝ} (ht : 0 < t) :
    volume s ≤ ENNReal.ofReal (9 ^ Module.finrank ℝ V) *
      volume (cthickening t (frontier D)) := by
  let F (i : s) := patch (thickening t D) (x i + y i)
  let G (i : s) := (x i - y i - (9:ℝ) • (x i + y i)) +ᵥ (9:ℝ) • F i
  have hmem (i j : s) : x i + y j ∈ thickening t D := self_subset_thickening ht D (hm i j)
  have ho (i : s) : IsOpen (F i) := patch_open isOpen_thickening _
  obtain ⟨I,hI,hd,hmeet⟩ := packing F ho (fun i => patch_nonempty (hmem i i))
  have hcover : s ⊆ ⋃ i ∈ I, G i := by
    intro v hv
    let i : s := ⟨v,hv⟩
    obtain ⟨j,hj,hij⟩ := hmeet i
    refine mem_biUnion hj ?_
    change i.val ∈ G j
    rw [he]
    exact crossed (hc.thickening t) (hmem i j) (hmem j i) hij
  have hsub : (⋃ i ∈ I, F i) ⊆ cthickening t (frontier D) := by
    apply iUnion₂_subset
    intro i _
    obtain ⟨u,hu,hi⟩ := hs i
    exact collar hc ht hu hi
  have hvol (i : s) : volume (G i) =
      ENNReal.ofReal (9 ^ Module.finrank ℝ V) * volume (F i) := by
    unfold G
    rw [measure_vadd,Measure.addHaar_smul_of_nonneg _ (by norm_num)]
  calc
    volume s ≤ volume (⋃ i ∈ I, G i) := measure_mono hcover
    _ ≤ ∑' i : I, volume (G i.val) := measure_biUnion_le volume hI G
    _ = ENNReal.ofReal (9 ^ Module.finrank ℝ V) * volume (⋃ i ∈ I, F i) := by
      simp_rw [hvol,ENNReal.tsum_mul_left]
      rw [measure_biUnion hI hd (fun i _ => (ho i).measurableSet)]
    _ ≤ _ := mul_le_mul_right (measure_mono hsub) _

/-- A vanishing boundary collar forces the displacement set to be null. -/
private theorem null {D s : Set V} (hD : IsCompact D) (hc : Convex ℝ D) (x y : s → V)
    (he : ∀ i : s, i.val = x i - y i) (hm : ∀ i j, x i + y j ∈ D)
    (hs : ∀ i, ∃ u : V, ‖u‖ = 1 ∧ ∀ z ∈ D, ⟪z,u⟫ ≤ ⟪x i + y i,u⟫) :
    volume s = 0 := by
  have hfront : IsCompact (frontier D) :=
    hD.of_isClosed_subset isClosed_frontier hD.isClosed.frontier_subset
  have hlim := tendsto_measure_cthickening_of_isCompact (μ := volume) hfront
  rw [hc.addHaar_frontier volume] at hlim
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (9 ^ Module.finrank ℝ V))
    hlim (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h
  apply le_antisymm _ zero_le
  apply ge_of_tendsto (h.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact estimate hc x y he hm hs ht

end GenericOrigin

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The differences of support points of two convex bodies in a common
direction form a null set. No full-dimensionality assumption is needed. -/
theorem exceptional_measure_zero (P Q : ConvexBody V) :
    volume {z : V | ∃ (u : sphere (0 : V) 1) (x y : V), x ∈ P ∧ y ∈ Q ∧
      ⟪x,u.val⟫ = P.innerSupportFun u.val ∧ ⟪y,u.val⟫ = Q.innerSupportFun u.val ∧ z = x-y} = 0 := by
  let s := {z : V | ∃ (u : sphere (0 : V) 1) (x y : V), x ∈ P ∧ y ∈ Q ∧
    ⟪x,u.val⟫ = P.innerSupportFun u.val ∧ ⟪y,u.val⟫ = Q.innerSupportFun u.val ∧ z = x-y}
  have hex (i : s) : ∃ (u : sphere (0 : V) 1) (x y : V), x ∈ P ∧ y ∈ Q ∧
      ⟪x,u.val⟫ = P.innerSupportFun u.val ∧ ⟪y,u.val⟫ = Q.innerSupportFun u.val ∧
      i.val = x-y := i.property
  choose u x y hx hy hPx hQy he using hex
  apply GenericOrigin.null (P.isCompact.add Q.isCompact) (P.convex.add Q.convex) x y he
    (fun i j => add_mem_add (hx i) (hy j))
  intro i
  refine ⟨(u i).val,mem_sphere_zero_iff_norm.mp (u i).property,?_⟩
  rintro _ ⟨a,ha,b,hb,rfl⟩
  rw [inner_add_left,inner_add_left,hPx,hQy]
  exact add_le_add (P.inner_le_innerSupportFun _ ha) (Q.inner_le_innerSupportFun _ hb)

end Dar
