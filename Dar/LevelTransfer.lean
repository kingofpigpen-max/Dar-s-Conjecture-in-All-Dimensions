module

public import Dar.LevelFacts

@[expose] public section

/-!
# Homology of the open levels in the contact span

The natural embedding of the sphere of the contact span identifies
the two inclusion maps. A deformation of the lower level into the
upper one makes this same map surjective. Its vanishing then gives
acyclicity of the lower level.
-/

open Metric Set Topology
open scoped Pointwise

namespace Dar.Vanishing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A B D : Set X} {f : C(Y,X)}

/-- Transfer the vanishing of an inclusion in the ambient sphere to
the inclusion of its preimages under an embedding. -/
theorem singular_preimage_zero (hf : IsEmbedding f) (hD : range f = D) (i : A ⊆ B)
    (k : ℕ) (hz : (singular X).induced k (inter_subset_inter_left D i) = 0) :
    (singular Y).induced k (preimage_mono (f := f) i) = 0 := by
  obtain ⟨u,v,h⟩ := (restrictionSquare hf hD i (ModuleCat.of ℝ ℝ) k).linearEquiv
  apply LinearMap.ext
  intro x
  apply v.injective
  have he := h x
  change v ((singular Y).induced k (preimage_mono (f := f) i) x) =
    (singular X).induced k (inter_subset_inter_left D i) (u x) at he
  rw [hz] at he
  exact he.trans (map_zero v).symm

/-- A homotopy on the lower level whose final map lands in the upper
one makes the inclusion surjective in every degree. -/
theorem acyclic_of_push (i : A ⊆ B) (hz : ∀ k, (singular X).induced k i = 0)
    (H : C(X,X)) (hp : MapsTo H B A)
    (F : unitInterval × B → X) (hc : Continuous F)
    (hB : ∀ t (u : B), F (t,u) ∈ B)
    (h0 : ∀ u : B, F (0,u) = u.val) (h1 : ∀ u : B, F (1,u) = H u.val) :
    ∀ k : ℕ, Subsingleton (singularGroup k ↥B) := by
  let p : C(↥B,↥A) := ⟨fun u => ⟨H u.val,hp u.property⟩,
    (H.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hh : (ContinuousMap.id ↥B).Homotopic ((ContinuousMap.inclusion i).comp p) := by
    refine ⟨{ toFun := fun z => ⟨F z,hB z.1 z.2⟩
              continuous_toFun := hc.subtype_mk _
              map_zero_left := fun u => Subtype.ext (h0 u)
              map_one_left := fun u => Subtype.ext (h1 u) }⟩
  intro k
  have hsurj := singular_induced_surjective k i p hh.symm
  rw [hz k] at hsurj
  constructor
  intro x y
  obtain ⟨v,rfl⟩ := hsurj x
  obtain ⟨w,rfl⟩ := hsurj y
  rfl

/-- The same conclusion for a continuous family of steps, with the
last step taken at an arbitrary positive time s. -/
theorem acyclic_of_step (i : A ⊆ B) (hz : ∀ k, (singular X).induced k i = 0)
    {s : ℝ} (hs : 0 < s) (g : ℝ → X → X) (hg : Continuous (Function.uncurry g))
    (h0 : ∀ u, g 0 u = u) (hmap : ∀ t ∈ Icc 0 s, MapsTo (g t) B B)
    (hpush : MapsTo (g s) B A) : ∀ k : ℕ, Subsingleton (singularGroup k ↥B) := by
  let H : C(X,X) := ⟨g s,hg.comp (continuous_const.prodMk continuous_id)⟩
  let F (z : unitInterval × B) := g (z.1.val * s) z.2.val
  have hc : Continuous F := hg.comp
    (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
      (continuous_subtype_val.comp continuous_snd))
  refine acyclic_of_push i hz H hpush F hc ?_ ?_ ?_
  · intro t u
    exact hmap _ ⟨mul_nonneg t.property.1 hs.le,mul_le_of_le_one_left hs.le t.property.2⟩
      u.property
  · intro u
    change g (0*s) u.val = u.val
    rw [zero_mul,h0]
  · intro u
    change g (1*s) u.val = g s u.val
    rw [one_mul]

end Dar.Vanishing

namespace Dar.Configuration
open Competitor Cut Schwarz Vanishing

variable {j r : ℕ} {w : ℝ} (A : Configuration w j r)

/-- The strict support inequality on the unit sphere of the contact span
with origin a. -/
def openLevel (a : A.S) (γ : ℝ) : Set ↥(sphere (0 : A.S) 1) :=
  {u | (1+γ) * h (-a.val +ᵥ A.C) (capDirection u) < h (-a.val +ᵥ A.K) (capDirection u)}

theorem isOpen_openLevel (a : A.S) (γ : ℝ) : IsOpen (A.openLevel a γ) :=
  isOpen_lt (continuous_const.mul
    ((Convex.continuous_innerSupportFun_sphere _).comp continuous_capDirection))
    ((Convex.continuous_innerSupportFun_sphere _).comp continuous_capDirection)

theorem openLevel_eq (a : A.S) (P : Supports (U (j+1))) (hK : P.K = h (-a.val +ᵥ A.K))
    (hC : P.C = h (-a.val +ᵥ A.C)) (γ : ℝ) :
    A.openLevel a γ = horizontalInclusion A.vertical ⁻¹' P.level γ := by
  unfold Supports.level
  rw [hK,hC]
  rfl

/-- Nonemptiness and vanishing of the inclusion on the sphere of the
contact span, with uniform bounds on the choice of origin and levels. -/
theorem level_transfer_near (hA : A.Affine) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : A.S, ‖a‖ < 1 → a.val ∈ interior (A.C : Set (E (j+1))) →
    ∀ P : Supports (U (j+1)), P.K = h (-a.val +ᵥ A.K) → P.C = h (-a.val +ᵥ A.C) →
    ∀ {lo hi : ℝ} (hl : 0 < lo) (hg : lo < hi), hi < δ →
      (A.levels P hl hg).Middle (j+1) →
      IsOpen (A.openLevel a lo) ∧ (A.openLevel a lo).Nonempty ∧
      ∃ i : A.openLevel a hi ⊆ A.openLevel a lo, ∀ k, (singular _).induced k i = 0 := by
  obtain ⟨δ,hδ,h⟩ := A.level_vanishing_near hA
  refine ⟨δ,hδ,?_⟩
  intro a ha ha' P hK hC lo hi hl hg hs hm
  obtain ⟨hne,_,hz⟩ := h a ha ha' P hK hC hl hg hs hm
  refine ⟨A.isOpen_openLevel a lo,?_⟩
  rw [A.openLevel_eq a P hK hC hi,A.openLevel_eq a P hK hC lo]
  have he := isEmbedding_horizontalInclusion A.vertical
  have hr := range_horizontalInclusion A.vertical
  constructor
  · obtain ⟨u,hu⟩ := hne
    let v := (restrictionHomeo he hr (P.level lo)).symm ⟨u,hu⟩
    exact ⟨v.val,v.property⟩
  · exact ⟨preimage_mono (P.antitone hg.le),
      fun k => singular_preimage_zero he hr (P.antitone hg.le) k (hz k)⟩

end Dar.Configuration
