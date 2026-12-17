module

public import Dar.FormChartCutoff
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-!
# A finite smooth partition on a closed level

The output cutoff is one on a neighborhood of the support of the
input weight. Summing the local products therefore gives the identity
on the entire closed superlevel, including its boundary.
-/

open Module Metric Filter TauCeti Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Halfspace

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {F B H Z : W → ℝ} {t p : ℝ} {e : Plane n}

structure LocalChart (F B : W → ℝ) (t : ℝ) (e : Plane n) where
  u : sphere (0 : W) 1
  A : Fitted o u F B t e
  C : Cutoff e (A.read u) A.D.target

namespace LocalChart

variable {o} (L : LocalChart o F B t e)

def core : Set (sphere (0 : W) 1) :=
  interior (L.A.region ∩ {v | L.C.θ (L.A.read v) = 1})

theorem mem_core : L.u ∈ L.core := by
  apply mem_interior_iff_mem_nhds.mpr
  refine inter_mem (L.A.open_region.mem_nhds L.A.center_mem) ?_
  exact (L.A.smooth_read L.A.center_mem).continuousAt.eventually L.C.plateau

theorem core_mem {v : sphere (0 : W) 1} (hv : v ∈ L.core) :
    v ∈ L.A.region ∧ L.C.θ (L.A.read v) = 1 :=
  interior_subset hv

end LocalChart

structure ChartCover (F B : W → ℝ) (t : ℝ) (e : Plane n) where
  family : Finset (LocalChart o F B t e)
  w : SmoothPartitionOfUnity family (𝓡 (n+1)) (sphere (0 : W) 1) {v | t ≤ onSphere F v}
  subordinate : w.IsSubordinate (fun i => i.val.core)

theorem chartCover_exists (he : ‖e‖ = 1) (hH : Support H) (hZ : Support Z)
    (hs : SmoothAway H) (hz : SmoothAway Z) (hp : p ∈ Icc (0 : ℝ) 1) (ht : 0 < t)
    (hg : ∀ v, onSphere (Z-H) v = t → GoodLevel o H Z p v) :
    Nonempty (ChartCover o (Z-H) (H + p • (Z-H)) t e) := by
  let I := LocalChart o (Z-H) (H + p • (Z-H)) t e
  let S := {v | t ≤ onSphere (Z-H) v}
  have hS : IsClosed S :=
    isClosed_le continuous_const ((hH.difference hZ).onSphere_smooth (n := n)).continuous
  have hcov : S ⊆ ⋃ i : I, i.core := by
    intro v hv
    obtain ⟨A⟩ := fitted_exists o v he hH hZ hs hz hp ht hg hv
    obtain ⟨C⟩ := cutoff_exists e (A.D.open_target.mem_nhds (A.read_mem A.center_mem))
    let i : I := ⟨v,A,C⟩
    exact mem_iUnion.mpr ⟨i,i.mem_core⟩
  obtain ⟨s,h⟩ := hS.isCompact.elim_finite_subcover (fun i : I => i.core)
    (fun _ => isOpen_interior) hcov
  have h' : S ⊆ ⋃ i : s, i.val.core := by
    intro v hv
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h hv)
    obtain ⟨hi',hv'⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hi'⟩,hv'⟩
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 (n+1)) hS
    (fun i : s => i.val.core) (fun _ => isOpen_interior) h'
  exact ⟨⟨s,w,hw⟩⟩

namespace ChartCover

variable {o} (D : ChartCover o F B t e)

theorem on_support (i : D.family) {v : sphere (0 : W) 1} (hv : v ∈ tsupport (D.w i)) :
    v ∈ i.val.A.region ∧ i.val.C.θ (i.val.A.read v) = 1 :=
  i.val.core_mem (D.subordinate i hv)

theorem weight_sum (v : sphere (0 : W) 1) (hv : t ≤ onSphere F v) :
    ∑ i : D.family, i.val.C.θ (i.val.A.read v) * D.w i v = 1 := by
  refine Eq.trans (b := ∑ i, D.w i v) (Finset.sum_congr rfl ?_)
    (D.w.sum_finsupport' v hv (Finset.subset_univ _))
  intro i _
  by_cases hm : v ∈ tsupport (D.w i)
  · rw [(D.on_support i hm).2,one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hm,mul_zero]

end ChartCover

end

end Dar.Forms.Projective.Pole
