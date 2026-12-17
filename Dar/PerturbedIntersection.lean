module

public import Dar.PerturbedConvergence

@[expose] public section

/-!
# Convergence of maximum intersections

When both bodies are translated together the intersection converges
as well. Hausdorff limits can only decrease the intersection set, and
equality of volumes makes that inclusion an equality.
-/

open MeasureTheory Set Filter Topology ConvexBody TopologicalSpace
open scoped Pointwise

namespace Dar.Perturbed
open Competitor

variable {n : ℕ} {K₀ L₀ X Y D : ConvexBody (E n)} {w : ℝ}
variable {K L C : ℕ → ConvexBody (E n)} {ε : ℕ → ℝ}

private theorem limit_le (hk : Tendsto K atTop (𝓝 X)) (hl : Tendsto L atTop (𝓝 Y))
    (hle : ∀ i, K i ≤ L i) : X ≤ Y := by
  apply le_iff_forall_innerSupportFun_sphere_le.mpr
  intro u
  have hc : Continuous (fun Z : ConvexBody (E n) => Z.innerSupportFun u.val) :=
    LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun A B => by
      rw [Real.dist_eq,NNReal.coe_one,one_mul]
      exact abs_innerSupportFun_sphere_sub_le_dist A B u)
  exact le_of_tendsto_of_tendsto' ((hc.tendsto _).comp hk) ((hc.tendsto _).comp hl)
    (fun i => le_iff_forall_innerSupportFun_sphere_le.mp (hle i) u)

private theorem nested_compact (hk : Tendsto K atTop (𝓝 X)) (hC : ∀ i, C i ≤ K i) :
    ∃ S : Set (ConvexBody (E n)), IsCompact S ∧ ∀ i, C i ∈ S := by
  have hu := NonemptyCompacts.isCompact_biUnion_coe_of_isCompact
    (hk.isCompact_insert_range.image ConvexBody.isometry_toNonemptyCompacts.continuous)
  refine ⟨_,isCompact_setOf_subset hu,fun i => ?_⟩
  intro x hx
  exact mem_biUnion (mem_image_of_mem _ (mem_insert_of_mem _ (mem_range_self i))) (hC i hx)

/-- In a convergent sequence of normalized pairs the intersections
converge in Hausdorff distance. -/
theorem tendsto_intersection (h : ∀ i, Normalized (K i) (L i))
    (hk : Tendsto K atTop (𝓝 X)) (hl : Tendsto L atTop (𝓝 Y))
    (hC : ∀ i, (C i : Set (E n)) = (K i : Set (E n)) ∩ L i)
    (hD : (D : Set (E n)) = (X : Set (E n)) ∩ Y) :
    Tendsto C atTop (𝓝 D) := by
  have h₁ : ∀ i, C i ≤ K i := fun i => (hC i).subset.trans inter_subset_left
  have h₂ : ∀ i, C i ≤ L i := fun i => (hC i).subset.trans inter_subset_right
  have hXY := Normalized.limit h hk hl
  obtain ⟨S,hS,hs⟩ := nested_compact hk h₁
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨A,_,ψ,hψ,ht⟩ := hS.tendsto_subseq (x := C ∘ φ) (fun i => hs (φ i))
  have hv : volume.real (A : Set (E n)) = 1 := by
    refine tendsto_nhds_unique ((continuous_volume_real.tendsto A).comp ht)
      (tendsto_const_nhds.congr fun i => ?_)
    change 1 = volume.real (C (φ (ψ i)) : Set (E n))
    rw [hC,(h _).unit]
  have hi : (interior (A : Set (E n))).Nonempty := by
    by_contra! he
    have hz : volume (A : Set (E n)) = 0 := A.convex.addHaar_eq_zero_iff_interior_eq_empty.mpr he
    simp [Measure.real,hz] at hv
  have ha : A ≤ X := limit_le ht ((hk.comp hφ).comp hψ.tendsto_atTop) (fun _ => h₁ _)
  have hb : A ≤ Y := limit_le ht ((hl.comp hφ).comp hψ.tendsto_atTop) (fun _ => h₂ _)
  have he : D = A := by
    apply ConvexBody.ext
    rw [hD]
    exact (PaperLib.Convex.eq_of_subset_of_volume_real_le A.isClosed
      (X.convex.inter Y.convex) hi (subset_inter ha hb) (X.isCompact.inter Y.isCompact).isBounded
      (hXY.unit.trans hv.symm).le).symm
  exact ⟨ψ,he.symm ▸ ht⟩

/-- In maximum position a single translation sequence suffices for
convergence of both summands and the intersection along a subsequence. -/
theorem common_inter_subseq (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (h₀ : Minimizer w 0 K₀ L₀ K₀ L₀) (hp : ∀ i, 0 < ε i)
    (hlim : Tendsto ε atTop (𝓝 0)) (hmin : ∀ i, Minimizer w (ε i) K₀ L₀ (K i) (L i))
    (hC : ∀ i, (C i : Set (E n)) = (K i : Set (E n)) ∩ L i) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → E n) (z : E n) (D : ConvexBody (E n)),
      StrictMono φ ∧ z ∈ Cut.maxSet K₀ L₀ ∧
      (D : Set (E n)) = (K₀ : Set (E n)) ∩ (z +ᵥ (L₀ : Set (E n))) ∧
      Tendsto (fun i => x i +ᵥ K (φ i)) atTop (𝓝 K₀) ∧
      Tendsto (fun i => x i +ᵥ L (φ i)) atTop (𝓝 (z +ᵥ L₀)) ∧
      Tendsto (fun i => x i +ᵥ C (φ i)) atTop (𝓝 D) := by
  obtain ⟨φ,x,z,hφ,hz,hk,hl⟩ := common_subseq hn hw hw' h₀ hp hlim hmin
  have h (i) := (hmin (φ i)).toNormalized.vadd (x i)
  have hxy := Normalized.limit h hk hl
  let D : ConvexBody (E n) := ⟨(K₀ : Set (E n)) ∩ ↑(z +ᵥ L₀),
    K₀.convex.inter (z +ᵥ L₀).convex,K₀.isCompact.inter (z +ᵥ L₀).isCompact,
    hxy.interior_inter_nonempty.mono interior_subset⟩
  refine ⟨φ,x,z,D,hφ,hz,by rw [← coe_vadd]; rfl,hk,hl,?_⟩
  apply tendsto_intersection h hk hl _ rfl
  intro i
  rw [coe_vadd,coe_vadd,coe_vadd,← vadd_set_inter,hC]

end Dar.Perturbed
