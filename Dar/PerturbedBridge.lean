module

public import Dar.PerturbedScale
public import Dar.EuclideanPair
public import Dar.Model
public import Dar.Coarse
public import Dar.Products

@[expose] public section

/-!
# Comparison with the unperturbed minimum problem

A normalized pair in Euclidean coordinates has the same three volumes
as a pair in the class defining the best constant. With zero perturbation,
the nth power of the quotient is exactly the original volume quotient.
-/

open Set MeasureTheory ConvexBody
open scoped Pointwise

namespace Dar
open Competitor

variable {n : ℕ} {K L C K₀ L₀ : ConvexBody (E n)} {P : Bodies n} {w : ℝ}

namespace Perturbed

theorem Normalized.interior_inter_nonempty (h : Normalized K L) :
    (interior ((K : Set (E n)) ∩ L)).Nonempty := by
  by_contra! he
  have he' : volume ((K : Set (E n)) ∩ L) = 0 :=
    (K.convex.inter L.convex).addHaar_eq_zero_iff_interior_eq_empty.mpr he
  have hh := h.unit
  rw [Measure.real,he',ENNReal.toReal_zero] at hh
  exact zero_ne_one hh

theorem Normalized.left (h : Normalized K L) :
    (interior (K : Set (E n))).Nonempty :=
  h.interior_inter_nonempty.mono (interior_mono inter_subset_left)

theorem Normalized.right (h : Normalized K L) :
    (interior (L : Set (E n))).Nonempty :=
  h.interior_inter_nonempty.mono (interior_mono inter_subset_right)

/-- Centering the intersection allows the use of product coordinates
without changing any of the volumes. -/
theorem Normalized.realize (h : Normalized K L) :
    ∃ P : Bodies n, P.M = 1 ∧ volume.real (K : Set (E n)) = volume.real P.K ∧
      volume.real (L : Set (E n)) = volume.real P.L ∧
      volume.real (↑(K+L) : Set (E n)) = P.volumes.sumVol := by
  obtain ⟨x,hx⟩ := h.interior_inter_nonempty
  let a := -x
  let X := a +ᵥ K
  let Y := a +ᵥ L
  have hi : (0 : E n) ∈ interior ((X : Set (E n)) ∩ Y) := by
    unfold X Y
    rw [coe_vadd,coe_vadd,← vadd_set_inter,interior_vadd]
    exact ⟨x,hx,neg_add_cancel x⟩
  let Z : ConvexBody (E n) := ⟨(X : Set (E n)) ∩ Y,X.convex.inter Y.convex,
    X.isCompact.inter_right Y.isClosed,⟨0,interior_subset hi⟩⟩
  have hh : Normalized X Y := h.vadd a
  obtain ⟨Q,pos,_,hm⟩ := euclidean_pair (C := Z) rfl hi hh.unit hh.maximum
  have h₁ := pos.left
  have h₂ := pos.right
  have h₃ := pos.sum
  simp only [X,Y,Selection.sum_translate,coe_vadd,Measure.real,measure_vadd] at h₁ h₂ h₃
  exact ⟨Q,hm,h₁,h₂,h₃⟩

theorem Normalized.coarse (h : Normalized K L) (hn : 0 < n) : v K * v L ≤ v (K+L) := by
  obtain ⟨Q,hm,h₁,h₂,h₃⟩ := h.realize
  apply le_of_pow_le_pow_left₀ hn.ne' (v_nonneg _)
  rw [mul_pow,v_pow hn,v_pow hn,v_pow hn,h₁,h₂,h₃]
  have hQ := Q.coarse
  rw [hm,mul_one] at hQ
  exact hQ

theorem Z_zero (D : ConvexBody (E n)) : Z 0 D = D := by
  apply ConvexBody.ext
  rw [Z,σ,zero_pow (by decide : 2 ≠ 0),zero_mul,coe_add,coe_smul,
    zero_smul_set (unitBall n).nonempty,add_zero]

/-- At a normalized pair and zero perturbation, there is only a change
from volume radii to volumes. -/
theorem quotient_zero_pow (hn : 0 < n) (w : ℝ) (K₀ L₀ : ConvexBody (E n)) (hm : P.M = 1)
    (hk : volume.real (K : Set (E n)) = volume.real P.K)
    (hl : volume.real (L : Set (E n)) = volume.real P.L)
    (hs : volume.real (↑(K+L) : Set (E n)) = P.volumes.sumVol) :
    quotient w 0 K₀ L₀ K L 1 ^ n = P.volumes.quotient w n := by
  have hp := mul_nonneg (v_nonneg K) (v_nonneg L)
  have hprod : (v K * v L)^n = P.volumes.prodVol := by
    rw [mul_pow,v_pow hn,v_pow hn,hk,hl]
    rfl
  have hM : P.volumes.maxVol = 1 := hm
  rw [quotient,T,Z_zero,Real.one_rpow,mul_one,zero_mul,sub_zero,div_pow,mul_pow,
    v_pow hn,hs,← Real.rpow_mul_natCast hp,mul_comm w (n : ℝ),Real.rpow_natCast_mul hp,
    hprod,DarVolumes.quotient,hM,Real.one_rpow,mul_one]
  rfl

end Perturbed

open Perturbed

theorem Competitor.Position.perturbed_min (pos : Position P K₀ L₀ C) (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (hp : (model.data w).Minimizer w n P) :
    Perturbed.Minimizer w 0 K₀ L₀ K₀ L₀ := by
  have hn' : 0 < n := by omega
  have h : Normalized K₀ L₀ := ⟨pos.inter ▸ pos.unit,pos.maximum⟩
  refine ⟨h,?_,?_⟩
  · rw [T,Real.one_rpow,mul_one,zero_mul,sub_zero]
    exact Real.rpow_pos_of_pos (mul_pos (v_pos h.left) (v_pos h.right)) _
  · intro X Y hxy ht
    obtain ⟨Q,hm,h₁,h₂,h₃⟩ := hxy.realize
    have hc : 0 < Perturbed.c w :=
      mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)
    have hq : 0 ≤ quotient w 0 K₀ L₀ X Y 1 :=
      div_nonneg (mul_nonneg hc.le (v_nonneg _)) ht.le
    apply le_of_pow_le_pow_left₀ hn'.ne' hq
    rw [quotient_zero_pow hn' w K₀ L₀ (P := P) hp.normalized pos.left pos.right pos.sum,
      quotient_zero_pow hn' w K₀ L₀ hm h₁ h₂ h₃]
    exact hp.attained.symm.le.trans
      ((model.best hw hw' (model.products w hw hw')).lower n hn' Q)

end Dar
