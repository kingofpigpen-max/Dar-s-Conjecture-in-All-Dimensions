module

public import Dar.Perturbed

@[expose] public section

/-!
# Rigidity of the penalty

The two Minkowski deficits and the arithmetic-geometric mean deficit
are individually nonnegative. Equality in the last term forces the
two homotheties supplied by Minkowski's inequality to have equal ratios.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise

namespace Dar.Perturbed
open Competitor

variable {n : ℕ} {K₀ L₀ K L : ConvexBody (E n)}

theorem weight_pos (hK : (interior (K₀ : Set (E n))).Nonempty)
    (hL : (interior (L₀ : Set (E n))).Nonempty) :
    0 < weight K₀ L₀ := Real.sqrt_pos_of_pos (div_pos (v_pos hL) (v_pos hK))

theorem minkowski_div (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty)
    (L : ConvexBody (E n)) : v L ≤ first K L / v K ^ (n-1) :=
  (le_div_iff₀' (pow_pos (v_pos hK) _)).mpr (minkowski hn K L)

private theorem amgm {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a*b) ≤ r*a + r⁻¹*b ∧
      (r*a + r⁻¹*b = 2 * Real.sqrt (a*b) ↔ r^2*a = b) := by
  have h : r*a + r⁻¹*b - 2 * Real.sqrt (a*b) =
      (Real.sqrt (r*a) - Real.sqrt (r⁻¹*b)) ^ 2 := by
    rw [sub_sq,Real.sq_sqrt (mul_nonneg hr.le ha),Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hr.le) hb),
      mul_assoc,← Real.sqrt_mul (mul_nonneg hr.le ha),show r*a*(r⁻¹*b) = a*b by field_simp]
    ring
  refine ⟨sub_nonneg.mp (h.symm ▸ sq_nonneg _),?_⟩
  rw [← sub_eq_zero,h,sq_eq_zero_iff,sub_eq_zero,
    Real.sqrt_inj (mul_nonneg hr.le ha) (mul_nonneg (inv_nonneg.mpr hr.le) hb),
    ← mul_right_inj' hr.ne',mul_inv_cancel_left₀ hr.ne',← mul_assoc,← sq]

theorem J_nonneg (hn : 2 ≤ n) (hK : (interior (K₀ : Set (E n))).Nonempty)
    (hL : (interior (L₀ : Set (E n))).Nonempty) (K L : ConvexBody (E n)) :
    0 ≤ J K₀ L₀ K L := by
  have hr := weight_pos hK hL
  exact sub_nonneg.mpr ((amgm hr (v_nonneg K) (v_nonneg L)).1.trans
    (add_le_add (mul_le_mul_of_nonneg_left (minkowski_div hn hK K) hr.le)
      (mul_le_mul_of_nonneg_left (minkowski_div hn hL L) (inv_nonneg.mpr hr.le))))

private theorem div_eq_iff_left {a b c : ℝ} (hb : b ≠ 0) : a/b = c ↔ a = b*c := by
  rw [div_eq_iff hb,mul_comm]

theorem J_eq_zero_iff (hn : 2 ≤ n) (hK₀ : (interior (K₀ : Set (E n))).Nonempty)
    (hL₀ : (interior (L₀ : Set (E n))).Nonempty)
    (hK : (interior (K : Set (E n))).Nonempty) (hL : (interior (L : Set (E n))).Nonempty) :
    J K₀ L₀ K L = 0 ↔
      ∃ r : ℝ, 0 < r ∧ ∃ x y : E n, K = x +ᵥ r • K₀ ∧ L = y +ᵥ r • L₀ := by
  have hp : 0 < n := by omega
  have ha := v_pos hK₀
  have hb := v_pos hL₀
  have hr := weight_pos hK₀ hL₀
  have hs : weight K₀ L₀ ^ 2 = v L₀ / v K₀ := Real.sq_sqrt (div_pos hb ha).le
  have ham := amgm hr (v_nonneg K) (v_nonneg L)
  have h₁ := mul_le_mul_of_nonneg_left (minkowski_div hn hK₀ K) hr.le
  have h₂ := mul_le_mul_of_nonneg_left (minkowski_div hn hL₀ L) (inv_nonneg.mpr hr.le)
  rw [J,sub_eq_zero]
  constructor
  · intro he
    have he₁ : first K₀ K / v K₀ ^ (n-1) = v K :=
      mul_left_cancel₀ hr.ne' (by linarith only [he,h₁,h₂,ham.1])
    have he₂ : first L₀ L / v L₀ ^ (n-1) = v L :=
      mul_left_cancel₀ (inv_ne_zero hr.ne') (by linarith only [he,h₁,h₂,ham.1])
    rw [he₁,he₂,ham.2,hs] at he
    obtain ⟨x,r,hr',hx⟩ := (minkowski_eq hn hK₀ hK).mp
      ((div_eq_iff_left (pow_pos ha _).ne').mp he₁)
    obtain ⟨y,s,hs',hy⟩ := (minkowski_eq hn hL₀ hL).mp
      ((div_eq_iff_left (pow_pos hb _).ne').mp he₂)
    rw [hx,hy,v_vadd,v_vadd,v_smul hp hr'.le,v_smul hp hs'.le,
      mul_left_comm,div_mul_cancel₀ _ ha.ne'] at he
    exact ⟨r,hr',x,y,hx,(mul_right_cancel₀ hb.ne' he).symm ▸ hy⟩
  · rintro ⟨r,hr',x,y,hx,hy⟩
    have he₁ : first K₀ K = v K₀ ^ (n-1) * v K :=
      (minkowski_eq hn hK₀ hK).mpr ⟨x,r,hr',hx⟩
    have he₂ : first L₀ L = v L₀ ^ (n-1) * v L :=
      (minkowski_eq hn hL₀ hL).mpr ⟨y,r,hr',hy⟩
    rw [(div_eq_iff_left (pow_pos ha _).ne').mpr he₁,(div_eq_iff_left (pow_pos hb _).ne').mpr he₂,
      ham.2,hs,hx,hy,v_vadd,v_vadd,v_smul hp hr'.le,v_smul hp hr'.le,
      mul_left_comm,div_mul_cancel₀ _ ha.ne']

theorem J_self (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty)
    (hL : (interior (L : Set (E n))).Nonempty) : J K L K L = 0 :=
  (J_eq_zero_iff hn hK hL hK hL).mpr ⟨1,one_pos,0,0,by simp,by simp⟩

end Dar.Perturbed
