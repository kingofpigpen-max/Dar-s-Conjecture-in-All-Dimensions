module

public import Dar.FormPoleSection

@[expose] public section

/-!
# The affine path between two support functions

Along the segment from H to Z the defining function is fixed at
Z − H. The transverse Hessian stays positive for every parameter
in the closed interval. Its chart expression has three joint
derivatives in the parameter and the spatial variables.
-/

open TauCeti Module Metric Bundle Filter ContinuousLinearMap Set
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {H Z : W → ℝ}

theorem second_line {F : W → ℝ} {x : W} (hF : ContDiffAt ℝ 2 F x)
    (hH : ContDiffAt ℝ 2 H x) (p : ℝ) :
    fderiv ℝ (fderiv ℝ (H + p • F)) x =
      fderiv ℝ (fderiv ℝ H) x + p • fderiv ℝ (fderiv ℝ F) x := by
  have he : fderiv ℝ (H + p • F) =ᶠ[𝓝 x] fderiv ℝ H + p • fderiv ℝ F := by
    filter_upwards [hF.eventually (by simp),hH.eventually (by simp)] with y hf hh
    rw [fderiv_add (hh.differentiableAt (by simp)) ((hf.differentiableAt (by simp)).const_smul p),
      fderiv_const_smul (hf.differentiableAt (by simp))]
    rfl
  have hd := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd' := (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [he.fderiv_eq,fderiv_add hd' (hd.const_smul p),fderiv_const_smul hd]

namespace Support

theorem difference (hH : Support H) (hZ : Support Z) : Defining (Z - H) where
  smooth x hx := ((hZ.smooth x hx).sub (hH.smooth x hx)).of_le (by norm_num)
  homogeneous x r hr := by simp only [Pi.sub_apply,hZ.homogeneous x r hr,hH.homogeneous x r hr,mul_sub]

theorem segment (hH : Support H) (hZ : Support Z) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    Support (H + p • (Z - H)) where
  smooth x hx := (hH.smooth x hx).add
    (contDiffAt_const.smul ((hZ.smooth x hx).sub (hH.smooth x hx)))
  homogeneous x r hr := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hH.homogeneous x r hr,
      (hH.difference hZ).homogeneous x r hr]
    ring
  positive x hx v hv := by
    have hf := (hH.difference hZ).smooth x hx
    have hh := (hH.smooth x hx).of_le (m := 2) (by norm_num)
    have he := second_line hf hh 1
    rw [one_smul,add_sub_cancel,one_smul] at he
    have h₀ := hH.positive x hx v hv
    have h₁ := hZ.positive x hx v hv
    rw [he] at h₁
    rw [second_line hf hh p]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul] at h₁ ⊢
    rcases hp.1.eq_or_lt with heq | hp'
    · simpa only [← heq,zero_mul,add_zero] using h₀
    · linarith [mul_nonneg (sub_nonneg.mpr hp.2) h₀.le,mul_pos hp' h₁]

end Support

namespace Pole

variable {n : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  (u : sphere (0 : W) 1)

theorem joint (hH : Support H) (hZ : Support Z) (q : ℝ × Plane n) :
    ContDiffAt ℝ 3 (Function.uncurry (fun p : ℝ => (H + p • (Z-H)) ∘ lift o u)) q := by
  have hl : ContDiffAt ℝ 3 (fun y : ℝ × Plane n => lift o u y.2) q :=
    ((lift_smooth o u).of_le (by norm_num)).contDiffAt.comp q contDiffAt_snd
  have hh := (hH.smooth _ (lift_ne o u q.2)).comp q hl
  have hz := (hZ.smooth _ (lift_ne o u q.2)).comp q hl
  exact hh.add (contDiffAt_fst.smul (hz.sub hh))

variable [FiniteDimensional ℝ W] {F : W → ℝ}

theorem regular_center (hF : Defining F)
    (hr : mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere F) u ≠ 0) :
    fderiv ℝ (onSphere F ∘ ψ o u) 0 ≠ 0 := by
  have hh : 0 < ⟪(u : W),(u : W)⟫ := by
    rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
    norm_num
  have he : (onSphere F ∘ ψ o u) ∘ σ o u =ᶠ[𝓝 u] onSphere F := by
    have ho : IsOpen {v : sphere (0 : W) 1 | 0 < ⟪(u : W),(v : W)⟫} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
    filter_upwards [ho.mem_nhds (x := u) hh] with v hv
    simp only [Function.comp_apply,ψ_σ o u hv]
  have hψ := (ψ_smooth o u (σ o u u)).mdifferentiableAt (by norm_num)
  have hf := (hF.onSphere_smooth (n := n) (ψ o u (σ o u u))).mdifferentiableAt (by norm_num)
  have hσ := (σ_smooth o u hh).mdifferentiableAt (by norm_num)
  intro hz
  have hz' : fderiv ℝ (onSphere F ∘ ψ o u) (σ o u u) = 0 := by rwa [σ_self]
  apply hr
  ext v
  rw [he.symm.mfderiv_eq (I := 𝓡 (n+1)) (I' := 𝓘(ℝ, ℝ)),comp_apply,mfderiv_comp_apply u
    (hf.comp _ hψ) hσ,mfderiv_eq_fderiv,hz']
  simp only [comp_apply,_root_.zero_apply,map_zero]

end Pole

end

end Dar.Forms.Projective
