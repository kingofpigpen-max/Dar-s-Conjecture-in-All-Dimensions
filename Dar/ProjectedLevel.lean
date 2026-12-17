module

public import Dar.IndexTest
public import Dar.Difference
public import Dar.SeparatingField

@[expose] public section

/-!
# The support gap on the sphere of the contact span

Orthogonal projection identifies the supports on this sphere and
takes exposed points to exposed points. The limiting directions thus
give a simultaneous test on a regular level for a sufficiently small cap.
-/

open Metric Set Filter Topology ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Configuration
open Cut Competitor Difference

variable {j r : ℕ} {w : ℝ} (A : Configuration w j r)
local notation "ΣA" => sphere (0 : A.S) 1

noncomputable def proj (K : ConvexBody (E (j+1))) : ConvexBody A.S :=
  K.map A.S.orthogonalProjectionOnto

theorem proj_support (K : ConvexBody (E (j+1))) (u : ΣA) :
    (A.proj K).innerSupportFun u.val = h K (capDirection u) := by
  apply le_antisymm
  · refine innerSupportFun_le_iff.mpr ?_
    intro y hy
    rw [← SetLike.mem_coe,proj,coe_map] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact K.inner_le_innerSupportFun _ hx
  apply innerSupportFun_le_iff.mpr
  intro x hx
  have hy : A.S.orthogonalProjectionOnto x ∈ A.proj K := by
    rw [← SetLike.mem_coe,proj,coe_map]
    exact mem_image_of_mem _ hx
  have he := (A.proj K).inner_le_innerSupportFun u.val hy
  rwa [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at he

theorem proj_exposed {K : ConvexBody (E (j+1))} {u : ΣA} {x : E (j+1)}
    (hx : x ∈ exposed K (capDirection u)) :
    A.S.orthogonalProjectionOnto x ∈ A.proj K ∧
      ⟪A.S.orthogonalProjectionOnto x,u.val⟫ = (A.proj K).innerSupportFun u.val := by
  constructor
  · rw [← SetLike.mem_coe,proj,coe_map]
    exact mem_image_of_mem _ hx.1
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,proj_support]
  exact hx.2

noncomputable def height := gap (A.proj A.K) (A.proj A.C)
noncomputable def displacements := Difference.set (A.proj A.K) (A.proj A.enlarged) (A.proj A.C)

theorem height_eq (γ : ℝ) (a : A.S) (u : ΣA) :
    A.height γ a u = h (-a.val +ᵥ A.K) (capDirection u) -
      (1+γ)*h (-a.val +ᵥ A.C) (capDirection u) := by
  rw [height,gap,proj_support,proj_support]
  simp only [h,innerSupportFun_vadd,inner_neg_left,capDirection,Submodule.coe_inner]
  ring

theorem projected_separation {u v : ΣA} {γ ρ : ℝ} {a : A.S}
    (hs : A.Separated (capDirection u) v.val.val a.val γ ρ) :
    ∃ z ∈ A.displacements γ a u, γ*ρ ≤ ⟪v.val,z⟫ := by
  obtain ⟨x,hx,y,hy,hle⟩ := hs
  let T := A.S.orthogonalProjectionOnto
  refine ⟨T (x-y-γ • (y-a.val)),?_,?_⟩
  · have hx' := A.proj_exposed hx
    refine ⟨T x,hx'.1,hx'.2,T y,?_,?_⟩
    · rcases hy with hy | ⟨hh,hy⟩
      · exact Or.inl (A.proj_exposed hy)
      exact Or.inr ⟨by rw [proj_support,proj_support,hh],A.proj_exposed hy⟩
    rw [map_sub,map_sub,map_smul,map_sub,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact hle

theorem choose_level {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ a : A.S, ‖a‖ < ε ∧ ∃ W : C(ΣA,A.S), (∀ u, ⟪u.val,W u⟫ = 0) ∧
      ∃ d : ℝ, 0 < d ∧ ∀ u, |A.height γ a u| ≤ d →
        ∀ z ∈ A.displacements γ a u, d ≤ ⟪W u,z⟫ := by
  obtain ⟨a,ha,hz⟩ := exists_origin (A.proj A.K) (A.proj A.enlarged) (A.proj A.C) hγ hε
  have hsub : (A.proj A.C : Set A.S) ⊆ A.proj A.enlarged := by
    simp only [proj,coe_map]
    exact image_mono A.sub_enlarged
  exact ⟨a,ha,separating_field _ _ (isCompact_graph _ _ _ _ _) (Difference.convex _ _ _ _ _ hsub)
    (Difference.nonempty _ _ _ _ _) hz (continuous_gap _ _ _ _) (inner_eq_gap _ _ _ _ _)⟩

theorem level_test :
    ∃ ρ g : ℝ, 0 < ρ ∧ 0 < g ∧ ∀ γ : ℝ, 0 < γ → γ ≤ g →
      ∀ a : A.S, ‖a‖ ≤ ρ → ∀ W : C(ΣA,A.S),
      (∀ u, A.height γ a u = 0 → ∀ z ∈ A.displacements γ a u, 0 < ⟪W u,z⟫) →
      ∀ s : ℝ, 0 < s → ∃ p : Ioo (0 : ℝ) 1, p.val ≤ s ∧ IndexTest (A.height γ a) (A.G p) W p.val := by
  obtain ⟨ρ,g,hr,hg,hs⟩ := A.limiting_direction
  refine ⟨ρ,g,hr,hg,?_⟩
  intro γ hγ hγ' a ha W hW s ht
  refine exists_index_test (continuous_gap _ _ _ _) A.G W ?_ ht
  intro x p u v hu hp hv
  obtain ⟨z,hz,hz'⟩ := A.projected_separation (u := u) (v := v) (a := a)
    (hs γ hγ hγ' a.val ha x p u v.val.val hu hp
      ((continuous_subtype_val.comp continuous_subtype_val).tendsto v |>.comp hv))
  exact ⟨z,inner_eq_gap _ _ _ _ _ _ _ hz,(mul_pos hγ hr).trans_le hz',fun he => hW u he z hz⟩

end Dar.Configuration
