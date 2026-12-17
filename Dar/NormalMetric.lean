module

public import Dar.NormalFields
public import Dar.FormTopCoefficient
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

@[expose] public section

/-!
# The metric on the normal domain

The derivative of the inclusion of a spherical domain in the ambient
space is isometric. The normal vector of a closed form therefore
controls its evaluation on every orthonormal frame.
-/

open TauCeti Bundle Module TopologicalSpace MeasureTheory Set Filter Metric exteriorPower
open scoped Manifold RealInnerProductSpace ContDiff Topology

namespace Dar.Vanishing

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m k l : ℕ} [Fact (finrank ℝ V = m+1)] {A : Opens (RadialSphere V)}

def embed (u : A) : V := u.val.val

omit [FiniteDimensional ℝ V] in
theorem embed_smooth (A : Opens (RadialSphere V)) :
    ContMDiff (𝓡 m) 𝓘(ℝ, V) ∞ (embed (A := A)) :=
  contMDiff_coe_sphere.comp contMDiff_subtype_val
theorem normalVector_apply (η : closedForms (𝓡 m) A k) (u : A)
    (z : Fin k → TangentSpace (𝓡 m) u) :
    alternatingFormEquiv V k (normalVector η u.val)
      (fun i => mfderiv (𝓡 m) 𝓘(ℝ, V) embed u (z i)) = (η.val : RoughForm (𝓡 m) A ℝ k) u z := by
  have ha : Nonempty A := ⟨u⟩
  let a := Classical.choice ha
  have hid : project a ∘ embed = id := funext fun v => project_eq a v.val v.property
  have h₁ := (embed_smooth (m := m) A u).mdifferentiableAt (by simp)
  have h₂ := (project_smooth (m := m) a u.property).mdifferentiableAt (by simp)
  have hh := mpullback_comp_at h₁ h₂ (η.val : RoughForm (𝓡 m) A ℝ k)
  rw [hid,mpullback_id] at hh
  rw [normalVector,dite_eq_left ha,LinearEquiv.apply_symm_apply]
  have h := DFunLike.congr_fun hh.symm z
  rw [mpullback_apply] at h
  exact h

omit [FiniteDimensional ℝ V] in
theorem inclusion_inner (u : A) (v w : TangentSpace (𝓡 m) u) :
    ⟪mfderiv (𝓡 m) (𝓡 m) ((↑) : A → RadialSphere V) u v,
      mfderiv (𝓡 m) (𝓡 m) ((↑) : A → RadialSphere V) u w⟫ = ⟪v,w⟫ := by
  rw [Manifold.inner_tangentSpace_open,Manifold.mfderiv_subtype_val]
  rfl

omit [FiniteDimensional ℝ V] in
theorem embed_inner (u : A) (v w : TangentSpace (𝓡 m) u) :
    ⟪mvfderiv (𝓡 m) embed u v,mvfderiv (𝓡 m) embed u w⟫ = ⟪v,w⟫ := by
  have hh := mfderiv_comp u (contMDiff_coe_sphere (E := V) (n := m) (m := 1)
    u.val |>.mdifferentiableAt one_ne_zero)
    ((contMDiff_subtype_val (I := 𝓡 m) (U := A) (n := 1) u).mdifferentiableAt one_ne_zero)
  change mfderiv (𝓡 m) 𝓘(ℝ, V) embed u = _ at hh
  unfold mvfderiv
  rw [hh]
  exact (inner_tangentSpace_sphere u.val _ _).symm.trans (inclusion_inner u v w)

variable [MeasurableSpace V] [BorelSpace V]

theorem volume_image {S : Set A} (hS : MeasurableSet S) :
    riemannianVolume (𝓡 m) (RadialSphere V) (Subtype.val '' S) = riemannianVolume (𝓡 m) A S :=
  riemannianVolume_image_of_inner_mfderiv hS Subtype.val_injective.injOn
    (fun u _ => inclusion_inner u)
def ambientBound (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (k : ℕ) :=
  ‖(alternatingFormEquiv V k).toLinearMap.toContinuousLinearMap‖

omit [MeasurableSpace V] [BorelSpace V] in
theorem normalVector_bound (η : closedForms (𝓡 m) A k) (u : A) :
    ‖(η.val : RoughForm (𝓡 m) A ℝ k) u‖ ≤ ambientBound V k * ‖normalVector η u.val‖ := by
  let L := mvfderiv (𝓡 m) embed u
  let F := alternatingFormEquiv V k (normalVector η u.val)
  have he : F.compContinuousLinearMap L = (η.val : RoughForm (𝓡 m) A ℝ k) u := by
    ext z
    exact normalVector_apply η u z
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro v
    rw [one_mul,norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner]
    exact le_of_eq (congrArg Real.sqrt (embed_inner u v v))
  rw [← he]
  refine (F.norm_compContinuousLinearMap_le L).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg L) hL)).trans ?_
  exact (alternatingFormEquiv V k).toLinearMap.toContinuousLinearMap.le_opNorm _

end

end Dar.Vanishing
