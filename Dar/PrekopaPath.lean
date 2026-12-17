module

public import Dar.PrekopaBarrier

@[expose] public section

/-!
# The differential inequality on a segment

Along a moving vector x + (s−t)y, the choice y = −J⁻¹J'x/2 makes
the second derivative at most −2⟪Jy,y⟫. We use this to test contact
with the strict comparison path.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Dar.Prekopa

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure PositivePath (J J' J'' : ℝ → V →L[ℝ] V) : Prop where
  continuous : ContinuousOn J (Icc 0 1)
  positive : ∀ t ∈ Icc (0:ℝ) 1, (J t).IsPositive
  definite : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, x ≠ 0 → 0 < ⟪J t x,x⟫
  deriv : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt J (J' t) t
  deriv2 : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt J' (J'' t) t
  symm : ∀ t ∈ Ioo (0:ℝ) 1, (J' t).toLinearMap.IsSymmetric
  curvature : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x : V, ∃ z, J t z = J' t x ∧ ⟪J'' t x,x⟫ ≤ ⟪J t z,z⟫

namespace PositivePath

variable {J J' J'' : ℝ → V →L[ℝ] V} (h : PositivePath J J' J'') {t : ℝ}
include h

theorem form_jet (ht : t ∈ Ioo (0:ℝ) 1) (x y : V) :
    Jet (fun s => ⟪J s x,y⟫) t ⟪J' t x,y⟫ ⟪J'' t x,y⟫ := by
  refine ⟨fun s => ⟪J' s x,y⟫,?_,rfl,?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    simpa using ((h.deriv s hs).clm_apply (hasDerivAt_const s x)).inner ℝ
      (hasDerivAt_const s y)
  · simpa using ((h.deriv2 t ht).clm_apply (hasDerivAt_const t x)).inner ℝ
      (hasDerivAt_const t y)

theorem moving_jet (ht : t ∈ Ioo (0:ℝ) 1) (x y : V) : ∃ d,
    Jet (fun s => ⟪J s (x + (s-t) • y),x + (s-t) • y⟫) t d
      (⟪J'' t x,x⟫ + 2*⟪J' t x,y⟫ + 2*⟪J' t y,x⟫ + 2*⟪J t y,y⟫) := by
  have hj : Jet (fun s => s-t) t 1 0 := by simpa using Jet.affine t 0 1
  have hm := (((h.form_jet ht x x).add (hj.mul (h.form_jet ht x y))).add
    (hj.mul (h.form_jet ht y x))).add ((hj.mul hj).mul (h.form_jet ht y y))
  simp only [sub_self,zero_mul,add_zero,zero_add,one_mul,mul_one,mul_zero] at hm
  refine ⟨⟪J' t x,x⟫ + ⟪J t x,y⟫ + ⟪J t y,x⟫,?_⟩
  convert hm using 1
  · ext s
    simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right]
    ring

theorem upper_jet (ht : t ∈ Ioo (0:ℝ) 1) (x : V) : ∃ y d e,
    Jet (fun s => ⟪J s (x + (s-t) • y),x + (s-t) • y⟫) t d e ∧ e ≤ -2*⟪J t y,y⟫ := by
  obtain ⟨z,hz,hz'⟩ := h.curvature t ht x
  obtain ⟨d,hd⟩ := h.moving_jet ht x ((-1/2:ℝ) • z)
  refine ⟨_,_,_,hd,?_⟩
  have hs : ⟪J' t z,x⟫ = ⟪J' t x,z⟫ := (h.symm t ht z x).trans (real_inner_comm _ _)
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right,hs,← hz]
  linarith only [hz']

variable {ι : Type*} [Fintype ι] {T : V →ₗ[ℝ] EuclideanSpace ℝ ι} {a b : ι → ℝ}

theorem no_touch {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (ht : t ∈ Ioo (0:ℝ) 1)
    {x : V} (hx : T x ≠ 0)
    (hl : ∀ s ∈ Icc (0:ℝ) 1, ∀ y, r * barrier T a b ε s y ≤ ⟪J s y,y⟫)
    (he : r * barrier T a b ε t x = ⟪J t x,x⟫) : False := by
  obtain ⟨y,d,e,hj,hle⟩ := h.upper_jet ht x
  obtain ⟨d',e',hb,hge⟩ := barrier_jet T a b ε t x y
  have hs := hj.sub (hb.const_mul r)
  have h0 : 0 ≤ e-r*e' := hs.nonneg (by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    simp only [sub_self,zero_smul,add_zero,← he]
    exact sub_nonneg.mpr (hl s (Ioo_subset_Icc_self hs) _))
  have hp := mul_pos hr (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hε)
    (barrier_pos T a b ε t hx))
  linarith only [hp,h0,hle,mul_le_mul_of_nonneg_left hge hr.le,hl t (Ioo_subset_Icc_self ht) y]

end PositivePath

end Dar.Prekopa
