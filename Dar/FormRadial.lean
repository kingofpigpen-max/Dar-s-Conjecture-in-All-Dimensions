module

public import Dar.FormRoundVolume

@[expose] public section

/-!
# Jacobian of a radial parametrization

Differentiating the lift adds a radial multiple to each column.
Alternation removes all such terms. The volume of the lifted frame
is therefore the spherical Jacobian times the radius to the power
of the ambient dimension.
-/

open TauCeti Module Metric Bundle Filter
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {m n : ℕ}

theorem radial_shear (φ : W [⋀^Fin (m+1)]→ₗ[ℝ] ℝ) (x : W) (y : Fin m → W) (c : Fin m → ℝ) :
    φ (Fin.cons x (fun i => y i + c i • x)) = φ (Fin.cons x y) := by
  let z := fun i => c i • x
  change φ.curryLeft x (y + z) = φ.curryLeft x y
  rw [AlternatingMap.map_add_univ,Finset.sum_eq_single Finset.univ]
  · simp
  · intro s _ hs
    obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hs)
    let v := s.piecewise y z
    have he : Function.update v i (c i • x) = v := by
      rw [show c i • x = v i from (Finset.piecewise_eq_of_notMem s y z hi).symm]
      exact Function.update_eq_self i v
    change φ.curryLeft x v = 0
    rw [← he,AlternatingMap.map_update_smul]
    have hz : φ.curryLeft x (Function.update v i x) = 0 := by
      change φ (Fin.cons x (Function.update v i x)) = 0
      exact φ.map_eq_zero_of_eq _ (i := 0) (j := i.succ) (by simp) (Fin.succ_ne_zero i).symm
    rw [hz,smul_zero]
  · simp

theorem radial_det (φ : W [⋀^Fin (m+1)]→ₗ[ℝ] ℝ) (x : W) (y : Fin m → W)
    (c : Fin m → ℝ) (a : ℝ) :
    φ (Fin.cons (a • x) (fun i => a • y i + c i • x)) = a^(m+1) * φ (Fin.cons x y) := by
  change φ.curryLeft (a • x) _ = _
  rw [map_smul,_root_.smul_apply,smul_eq_mul]
  have he := radial_shear φ x (fun i => a • y i) c
  change a * φ (Fin.cons x (fun i => a • y i + c i • x)) = _
  rw [he]
  change a * φ.curryLeft x (fun i => a • y i) = a^(m+1) * φ.curryLeft x y
  rw [AlternatingMap.map_smul_univ _ (fun _ => a) y]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,pow_succ]
  ring

variable [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {ψ : V → sphere (0 : W) 1} {a : V → ℝ} {x : V}

theorem radial_jacobian (hψ : ContMDiffAt 𝓘(ℝ, V) (𝓡 (n+1)) 1 ψ x)
    (ha : DifferentiableAt ℝ a x) :
    o.volumeForm (Fin.cons (a x • (ψ x : W)) fun i =>
      fderiv ℝ (a • (fun y => (ψ y : W))) x (b i)) =
      a x ^ (n+2) * parameterVolume b o.sphereOrientation ψ x := by
  let p := fun y => (ψ y : W)
  have hc := (contMDiff_coe_sphere (E := W) (n := n+1) (m := 1) (ψ x)).mdifferentiableAt
    one_ne_zero
  have hd : DifferentiableAt ℝ p x :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiff_coe_sphere (m := 1) _).comp x hψ) |>.differentiableAt
      one_ne_zero
  have he (v : V) :
      mvfderiv (𝓡 (n+1)) ((↑) : sphere (0 : W) 1 → W) (ψ x)
        (mfderiv 𝓘(ℝ, V) (𝓡 (n+1)) ψ x v) = fderiv ℝ p x v :=
    (mvfderiv_comp_apply x hc (hψ.mdifferentiableAt one_ne_zero) v).symm.trans
      (mvfderiv_eq_fderiv_apply p x v)
  rw [parameterVolume,round_volume,Orientation.sphereVolumeForm_apply,fderiv_smul ha hd]
  simp only [he]
  exact radial_det o.volumeForm (ψ x : W) (fun i => fderiv ℝ p x (b i))
    (fun i => fderiv ℝ a x (b i)) (a x)

end

end Dar.Forms.Projective
