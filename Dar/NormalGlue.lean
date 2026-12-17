module

public import Dar.NormalFields
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-!
# Gluing representatives of a fixed period class

A primitive of the difference of two representatives need only be defined
on the smaller open set. Multiply the primitive by a smooth cutoff and
extend it by zero before taking the exterior derivative.
-/

open TauCeti Module Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Dar.Vanishing

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m k : ℕ} [Fact (finrank ℝ V = m+1)] {A B : Opens (RadialSphere V)}
  {S : Set (RadialSphere V)}

private theorem primitive_extension (i : A ≤ B) (α : SmoothForm (𝓡 m) A ℝ k)
    (hs : IsCompact S) (hS : S ⊆ A) :
    ∃ β : SmoothForm (𝓡 m) B ℝ k, ∀ x : A, x.val ∈ S →
      mextDeriv β.val (Opens.inclusion i x) = mextDeriv α.val x := by
  have h₁ : IsClosed {x : B | x.val ∉ A} := A.isOpen.isClosed_compl.preimage continuous_subtype_val
  have h₂ : IsClosed {x : B | x.val ∈ S} := hs.isClosed.preimage continuous_subtype_val
  have hd : Disjoint {x : B | x.val ∉ A} {x : B | x.val ∈ S} :=
    Set.disjoint_left.mpr fun _ hx hy => hx (hS hy)
  obtain ⟨ρ,h₀,h₁',_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 m)
    (n := ⊤) h₁ h₂ hd
  let β : SmoothForm (𝓡 m) B ℝ k :=
    ⟨RoughForm.extendByZero B (fun y : A => ρ (Opens.inclusion i y) • α.val y),
      (α.isSmoothForm.extendByZero_smul i ρ.contMDiff
        (eventually_nhdsSet_iff_forall.mp h₀)).mem_smoothBundleForms⟩
  refine ⟨β,fun x hx => ?_⟩
  have he : ∀ᶠ y in 𝓝 x, (fun y : A => ρ (Opens.inclusion i y) • α.val y) y = α.val y := by
    have hu := eventually_nhdsSet_iff_forall.mp h₁' (Opens.inclusion i x) hx
    filter_upwards [(continuous_inclusion i).continuousAt.eventually hu] with y hy
    rw [hy,one_smul]
  rw [← mpullback_inclusion_apply i (mextDeriv β.val),mpullback_inclusion_mextDeriv,
    RoughForm.mpullback_inclusion_extendByZero]
  exact mextDeriv_congr_of_eventuallyEq he

theorem normalVector_congr (φ ξ : closedForms (𝓡 m) A k) {u : RadialSphere V}
    (hu : u ∈ A) (he : φ.val.val ⟨u,hu⟩ = ξ.val.val ⟨u,hu⟩) :
    normalVector φ u = normalVector ξ u := by
  have h : Nonempty A := ⟨⟨u,hu⟩⟩
  rw [normalVector,normalVector,dite_eq_left h,dite_eq_left h]
  apply congrArg (alternatingFormEquiv V k).symm
  have he' : φ.val.val (project (Classical.choice h) u) =
      ξ.val.val (project (Classical.choice h) u) := by rw [project_eq _ _ hu,he]
  apply ContinuousAlternatingMap.ext
  intro v
  refine (mpullback_apply (I := 𝓘(ℝ,V)) (I' := 𝓡 m)
    (project (Classical.choice h)) φ.val.val u.val v).trans ?_
  refine Eq.trans ?_ (mpullback_apply (I := 𝓘(ℝ,V)) (I' := 𝓡 m)
    (project (Classical.choice h)) ξ.val.val u.val v).symm
  rw [he']

set_option maxHeartbeats 600000 in
theorem normal_glue (i : A ≤ B) (hk : 1 ≤ k)
    (η : closedForms (𝓡 m) B k) (ξ : closedForms (𝓡 m) A k)
    (hξ : periods (𝓡 m) A hk ξ =
      (periods (𝓡 m) B hk η).comp ((singular _).induced k
        (show (A : Set (RadialSphere V)) ⊆ B from i)))
    (hs : IsCompact S) (hS : S ⊆ A) :
    ∃ φ : closedForms (𝓡 m) B k, periods (𝓡 m) B hk φ = periods (𝓡 m) B hk η ∧
      EqOn (normalVector φ) (normalVector ξ) S := by
  cases k with
  | zero => omega
  | succ k =>
    let e := closedForms.mpullback (Opens.inclusion i) (contMDiff_inclusion i)
      (I := 𝓡 m) (I' := 𝓡 m) (k+1)
    have hz : periods (𝓡 m) A hk (ξ - e η) = 0 := by
      refine ((periods (𝓡 m) A hk).map_sub ξ (e η)).trans (sub_eq_zero.mpr ?_)
      exact hξ.trans (periods_restrict (𝓡 m) hk i η).symm
    have hp := (periods_eq_zero_iff (𝓡 m) A hk _).mp hz
    rw [exactForms_succ,LinearMap.mem_range] at hp
    obtain ⟨α,hα⟩ := hp
    obtain ⟨β,hβ⟩ := primitive_extension i α hs hS
    let δ : closedForms (𝓡 m) B (k+1) := ⟨_,mextDerivₗ_mem_closedForms (𝓡 m) k β⟩
    have hδ : periods (𝓡 m) B hk δ = 0 := by
      apply (periods_eq_zero_iff (𝓡 m) B hk δ).mpr
      rw [exactForms_succ,LinearMap.mem_range]
      exact ⟨β,rfl⟩
    refine ⟨η + δ,((periods (𝓡 m) B hk).map_add η δ).trans (by rw [hδ,add_zero]),?_⟩
    intro u hu
    have hu' := hS hu
    rw [← normalVector_restrict i _ hu']
    apply normalVector_congr _ _ hu'
    let x : A := ⟨u,hu'⟩
    change (e (η + δ)).val.val x = ξ.val.val x
    have hd : (e δ).val.val x = (ξ - e η).val.val x := by
      rw [← hα,mextDerivₗ_apply]
      refine Eq.trans ?_ (hβ x hu)
      unfold e
      rw [closedForms.coe_mpullback,SmoothForm.coe_mpullback,mpullback_inclusion_apply]
      exact congrFun (mextDerivₗ_apply (𝓡 m) k β) _
    rw [e.map_add,Submodule.coe_add,Submodule.coe_add,Pi.add_apply,hd,
      Submodule.coe_sub,Submodule.coe_sub,Pi.sub_apply,add_sub_cancel]

/-- Ambient fields representing a given period functional. -/
def normalFields (A : Opens (RadialSphere V)) (hk : 1 ≤ k)
    (φ : Module.Dual ℝ (singularGroup k A)) : Set (RadialSphere V → ⋀[ℝ]^k V) :=
  {v | ∃ η : closedForms (𝓡 m) A k, periods (𝓡 m) A hk η = φ ∧ v = normalVector η}

/-- A cost depending only on values on a compact set has the same infimum
over all representatives of a class as over all representatives of its
restriction to any open neighborhood of the compact set. -/
theorem normal_infimum (i : A ≤ B) (hk : 1 ≤ k)
    (φ : Module.Dual ℝ (singularGroup k B)) (hs : IsCompact S) (hS : S ⊆ A)
    (E : (RadialSphere V → ⋀[ℝ]^k V) → ENNReal)
    (he : ∀ v w, EqOn v w S → E v = E w) :
    (⨅ v : normalFields (m := m) B hk φ, E v.val) =
      ⨅ w : normalFields (m := m) A hk (φ.comp ((singular _).induced k
        (show (A : Set (RadialSphere V)) ⊆ B from i))), E w.val := by
  apply le_antisymm
  · apply le_iInf
    rintro ⟨_,ξ,hξ,rfl⟩
    obtain ⟨η,hη⟩ := periods_surjective (𝓡 m) B hk φ
    obtain ⟨ψ,hψ,hg⟩ := normal_glue i hk η ξ (by rw [hη]; exact hξ) hs hS
    exact iInf_le_of_le ⟨_,ψ,hψ.trans hη,rfl⟩ (he _ _ hg).le
  · apply le_iInf
    rintro ⟨_,η,hη,rfl⟩
    have hr := periods_restrict (𝓡 m) hk i η
    rw [hη] at hr
    exact iInf_le_of_le ⟨_,_,hr,rfl⟩ (he _ _ fun _ hu => normalVector_restrict i η (hS hu)).le

end Dar.Vanishing
