module

public import Dar.FormPole

@[expose] public section

/-!
# Inverting radial projection on the open hemisphere

Divide by the height above the equatorial plane and read the
horizontal coordinates with the adjoint of the tangent frame.
-/

open TauCeti Module Metric Bundle Filter ContinuousLinearMap
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  (u : sphere (0 : W) 1)

def coords : W →L[ℝ] Plane n := adjoint (horizontal o u)

theorem coords_lift (x : Plane n) : coords o u (lift o u x) = x := by
  apply ext_inner_right ℝ
  intro y
  rw [coords,adjoint_inner_left,lift,inner_add_left,horizontal_orthogonal,
    zero_add,horizontal_inner]

theorem lift_coords {z : W} (hz : ⟪(u : W),z⟫ = 1) : lift o u (coords o u z) = z := by
  have he : ⟪(u : W),z - (u : W)⟫ = 0 := by
    rw [inner_sub_right,hz,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,sub_self]
  obtain ⟨x,hx⟩ := horizontal_surj o u he
  have hx' : lift o u x = z := by rw [lift,hx,add_comm,sub_add_cancel]
  rw [← hx',coords_lift]

def σ (v : sphere (0 : W) 1) : Plane n :=
  coords o u (⟪(u : W),(v : W)⟫⁻¹ • (v : W))

theorem σ_smooth {v : sphere (0 : W) 1} (hv : 0 < ⟪(u : W),(v : W)⟫) :
    ContMDiffAt (𝓡 (n+1)) 𝓘(ℝ, Plane n) 2 (σ o u) v := by
  have h : ContDiffAt ℝ 2 (fun z : W => coords o u (⟪(u : W),z⟫⁻¹ • z)) (v : W) :=
    (coords o u).contDiff.contDiffAt.comp _ (((innerSL ℝ (u : W)).contDiff.contDiffAt.inv
      hv.ne').smul contDiffAt_id)
  exact h.contMDiffAt.comp v (contMDiff_coe_sphere v)

theorem σ_ψ (x : Plane n) : σ o u (ψ o u x) = x := by
  have hh : ⟪(u : W),(ψ o u x : W)⟫ = (radius o u x)⁻¹ := by
    change ⟪(u : W),(radius o u x)⁻¹ • lift o u x⟫ = _
    rw [real_inner_smul_right,height,mul_one]
  rw [σ,hh,inv_inv,lift_eq,coords_lift]

theorem ψ_σ {v : sphere (0 : W) 1} (hv : 0 < ⟪(u : W),(v : W)⟫) :
    ψ o u (σ o u v) = v := by
  have hz : ⟪(u : W),⟪(u : W),(v : W)⟫⁻¹ • (v : W)⟫ = 1 := by
    rw [real_inner_smul_right,inv_mul_cancel₀ hv.ne']
  apply Subtype.ext
  change ‖lift o u (σ o u v)‖⁻¹ • lift o u (σ o u v) = (v : W)
  rw [σ,lift_coords o u hz,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hv),inv_smul_smul₀ (inv_pos.mpr hv).ne']

theorem σ_self : σ o u u = 0 := by
  rw [σ,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,inv_one,one_smul]
  simpa only [lift,map_zero,add_zero] using coords_lift o u 0

theorem ψ_zero : ψ o u 0 = u := by
  rw [← σ_self o u]
  exact ψ_σ o u (by rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]; norm_num)

end

end Dar.Forms.Projective.Pole
