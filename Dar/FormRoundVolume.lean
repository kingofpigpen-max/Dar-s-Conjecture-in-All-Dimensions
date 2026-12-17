module

public import Dar.FormSectionEstimate

@[expose] public section

/-!
# The round volume as a radial determinant

The Riemannian top form for the outward orientation agrees with
contraction of ambient volume by the radius. This also fixes the
normalization in a projective parametrization.
-/

open TauCeti Module Metric Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))

theorem round_volume (u : sphere (0 : W) 1) :
    riemannianVolumeForm o.sphereOrientation u = o.sphereVolumeForm.1 u := by
  let p := o.sphereOrientation.orientationAt u
  have hdim : finrank ℝ (TangentSpace (𝓡 (n+1)) u) = n+1 := finrank_euclideanSpace_fin
  let b := p.finOrthonormalBasis (Nat.succ_pos n) hdim
  have hb : b.toBasis.orientation = p := p.finOrthonormalBasis_orientation (Nat.succ_pos n) hdim
  let v : Fin (n+1+1) → W := Fin.cons (u : W) fun i =>
    mvfderiv (𝓡 (n+1)) ((↑) : sphere (0 : W) 1 → W) u (b i)
  have hp : 0 < o.volumeForm v :=
    (o.orientation_eq_orientationAt_sphereOrientation_iff b.toBasis).mp hb
  have hv : Pairwise fun i j => ⟪v i,v j⟫ = 0 := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact inner_coe_mvfderiv_subtypeVal_sphere u _
    · rw [real_inner_comm]
      exact inner_coe_mvfderiv_subtypeVal_sphere u _
    · simp only [v,Fin.cons_succ,← inner_tangentSpace_sphere,b.inner_eq_ite]
      simp [show _ ≠ _ from mt (congrArg Fin.succ) hij]
  have hn (i) : ‖v i‖ = 1 := by
    cases i using Fin.cases with
    | zero => exact norm_eq_of_mem_sphere u
    | succ i =>
      have h : ‖v i.succ‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [v,Fin.cons_succ,← inner_tangentSpace_sphere,b.inner_eq_ite,ite_true]
      nlinarith [norm_nonneg (v i.succ)]
  have he : o.sphereVolumeForm.1 u b = 1 := by
    rw [Orientation.sphereVolumeForm_apply]
    change o.volumeForm v = 1
    rw [← abs_of_pos hp,o.abs_volumeForm_apply_of_pairwise_orthogonal hv]
    simp only [hn,Finset.prod_const_one]
  have eq (φ : Form (TangentSpace (𝓡 (n+1)) u) (n+1)) :
      φ.toAlternatingMap = φ b • b.toBasis.det :=
    φ.toAlternatingMap.eq_smul_basis_det b.toBasis
  ext z
  exact DFunLike.congr_fun ((eq (riemannianVolumeForm o.sphereOrientation u)).trans
    ((congrArg (fun c : ℝ => c • b.toBasis.det)
      ((riemannianVolumeForm_apply_orthonormal o.sphereOrientation u b hb).trans he.symm)).trans
        (eq (o.sphereVolumeForm.1 u)).symm)) z

end

end Dar.Forms.Projective
