module

public import Dar.TransverseForms
public import Dar.FaceMean

@[expose] public section

/-!
# Geometric mean on a common section chart

The transformed integrals are marginals of a log-concave
scalar density times the exterior power of a positive affine
field. The quotient map is fixed over the three fibers.
-/

open Module Set MeasureTheory
open scoped RealInnerProductSpace

namespace Dar.Transverse
open Prekopa

theorem null_mean {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {w : ℝ} {r : ℕ} {U V' D : Operator V} (hw : w ∈ Ioo (0:ℝ) 1)
    (hz : ∀ v, ⟪U v,v⟫ = 0 ∧ ⟪V' v,v⟫ = 0 ∧ 0 ≤ ⟪D v,v⟫) (v : V) :
    GeometricMean.mean w (fun z => ⟪U z,z⟫) (fun z => ⟪V' z,z⟫) v ≤ Perturbed.c w^r * ⟪D v,v⟫ := by
  have he := GeometricMean.homogeneous w (le_refl (0:ℝ))
    (fun z => ⟪U z,z⟫) (fun z => ⟪V' z,z⟫) v
  simp only [zero_mul] at he
  simp only [fun z => (hz z).1,fun z => (hz z).2.1,he]
  exact mul_nonneg (pow_nonneg (mul_nonneg (Real.rpow_nonneg hw.1.le _)
    (Real.rpow_nonneg (sub_nonneg.mpr hw.2.le) _)) _) (hz v).2.2

namespace Sheet

variable {G X Y F : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : Sheet G X Y F)
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  {k r : ℕ} {w : ℝ} {U V D : Operator (↥(⋀[ℝ]^k G))}

theorem mean (hw : w ∈ Ioo (0:ℝ) 1) (hm : S.Midpoint) (hr : S.Represents w r U V D)
    (v : ⋀[ℝ]^k G) :
    GeometricMean.mean w (fun z => ⟪U z,z⟫) (fun z => ⟪V z,z⟫) v ≤ Perturbed.c w^r * ⟪D v,v⟫ := by
  rcases lt_or_ge (finrank ℝ S.space) k with hk | hk
  · apply null_mean hw _ v
    intro z
    simp only [hr.1,hr.2.1,hr.2.2,S.form_zero hk,mul_zero,le_refl,and_self]
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨R,hR⟩ := hm.extension
  have h₀ := affine_marginal l S.joint.isOpen S.joint.convex S.compact
    (pos_R hR) (definite_R hR) (scalar_smooth hR) (scalar_positive hR) (scalar_log hR) S.left
  have h₁ := affine_marginal l S.joint.isOpen S.joint.convex S.compact
    (pos_R hR) (definite_R hR) (scalar_smooth hR) (scalar_positive hR) (scalar_log hR) S.right
  have h := affine_prekopa l S.joint.isOpen S.joint.convex S.compact
    (pos_R hR) (definite_R hR) (scalar_smooth hR) (scalar_positive hR) (scalar_log hR)
    S.left S.right hw
  refine Boundary.mean_of_face hw (S.bridge hl.symm) (S.bridge_surjective hl.symm)
    h₀.1 h₁.1 ?_ ?_ ?_ h v
  · intro z
    rw [hr.1,form_eq hR hl.symm]
  · intro z
    rw [hr.2.1,form_eq hR hl.symm]
  · intro z
    rw [hr.2.2,form_eq hR hl.symm]

end Sheet

end Dar.Transverse
