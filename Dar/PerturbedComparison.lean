module

public import Dar.PerturbedDensity
public import Dar.PerturbedFactor

@[expose] public section

/-!
# Uniform surface area comparison under regularization

The two density inequalities have the same sum term. The scalar
estimate therefore applies with the effective volumes, and the
resulting comparison factor converges to the original factor.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped Pointwise ENNReal

namespace Dar.Perturbed
open Competitor

variable {j : ℕ} {ε w : ℝ} {K₀ L₀ K L C : ConvexBody (E (j+1))}
    {μ ν : Measure (U (j+1))}

theorem Minimizer.area_lower (h : Minimizer w ε K₀ L₀ K L)
    (hj : 1 ≤ j) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 ≤ ε)
    (hc : Contacts K L C μ ν) (hk : 0 ∈ interior (K : Set (E (j+1)))) :
    charged (ratio w ε K₀ L₀ K L) (Z ε (K+L)) + ENNReal.ofReal ((2*w-1)*(v K*v L)^w) • μ ≤
      charged (prefactor w ε K L / volume.real (K : Set (E (j+1)))) K := by
  rw [h.area_identity (by omega) hw hw' hε hc hk]
  apply Measure.le_add_right
  exact add_le_add (Measure.le_add_right le_rfl) le_rfl

theorem Minimizer.density_lower (h : Minimizer w ε K₀ L₀ K L)
    (hj : 1 ≤ j) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 ≤ ε)
    (hc : Contacts K L C μ ν) (hk : 0 ∈ interior (K : Set (E (j+1))))
    (hl : 0 ∈ interior (L : Set (E (j+1)))) (W : Measure (U (j+1))) [IsFiniteMeasure W] :
    ∀ᵐ u ∂W,
      dens (surface (K+L)) W u / (ratio w ε K₀ L₀ K L)⁻¹ +
        (2*w-1)*((v K*v L)^w * dens μ W u) ≤
      dens (surface K) W u / (w*volume.real (K : Set (E (j+1))) / prefactor w ε K L / w) := by
  have := hc.finite
  have hn := Nat.succ_pos j
  have ha := h.toNormalized.prefactor_pos hw hε
  have hb : 0 < volume.real (K : Set (E (j+1))) :=
    (pow_pos (v_pos h.toNormalized.left) _).trans_eq (v_pow hn K)
  have hr := h.ratio_pos hn
  have ht : 0 < w := by linarith
  have hd := mul_nonneg (by linarith : 0 ≤ 2*w-1)
    (Real.rpow_nonneg (mul_nonneg (v_nonneg K) (v_nonneg L)) w)
  have := scale_finite μ ((2*w-1)*(v K*v L)^w)
  filter_upwards [dens_mono W (h.area_lower hj hw hw' hε hc hk),
    dens_add (charged (ratio w ε K₀ L₀ K L) (Z ε (K+L)))
      (ENNReal.ofReal ((2*w-1)*(v K*v L)^w) • μ) W,
    dens_smul (surface (Z ε (K+L))) W hr.le, dens_smul μ W hd,
    dens_smul (surface K) W (div_pos ha hb).le,
    dens_mono W (surface_Z hj (add_inside hk hl) ε)] with u h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₂] at h₁
  unfold charged at h₁
  unfold surface at h₃ h₅
  rw [h₃,h₄,h₅] at h₁
  rw [div_inv_eq_mul,mul_comm _ (ratio _ _ _ _ _ _),← mul_assoc (2*w-1)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₆ hr.le) le_rfl).trans (h₁.trans_eq ?_)
  field_simp
  rfl

theorem Minimizer.area_comparison (h : Minimizer w ε K₀ L₀ K L)
    (hj : 1 ≤ j) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 ≤ ε)
    (hc : Contacts K L C μ ν) (hi : (C : Set (E (j+1))) = (K : Set (E (j+1))) ∩ L) :
    surface C ≤ charged (factor w ε K₀ L₀ K L) K ∧
      surface C ≤ charged (factor w ε K₀ L₀ K L) L := by
  have hn := Nat.succ_pos j
  have hin := hc.inside
  rw [hi,interior_inter] at hin
  let W := (surface K + surface L) + (surface (K+L) + surface C)
  have : IsFiniteMeasure W := by unfold W; infer_instance
  have hab : surface K + surface L ≤ W := Measure.le_add_right le_rfl
  have htc : surface (K+L) + surface C ≤ W := Measure.le_add_left le_rfl
  have hK : surface K ≪ W := Measure.absolutelyContinuous_of_le ((Measure.le_add_right le_rfl).trans hab)
  have hL : surface L ≪ W := Measure.absolutelyContinuous_of_le ((Measure.le_add_left le_rfl).trans hab)
  have hD : surface (K+L) ≪ W := Measure.absolutelyContinuous_of_le ((Measure.le_add_right le_rfl).trans htc)
  have hC : surface C ≪ W := Measure.absolutelyContinuous_of_le ((Measure.le_add_left le_rfl).trans htc)
  have := hc.finite
  have := hc.symm.finite
  have hr := h.ratio_pos hn
  have ha := h.toNormalized.prefactor_pos hw hε
  have hw₀ : 0 < w := by linarith
  have hX := v_pos h.toNormalized.left
  have hY := v_pos h.toNormalized.right
  have hX' := (pow_pos hX _).trans_eq (v_pow hn K)
  have hY' := (pow_pos hY _).trans_eq (v_pow hn L)
  have h₁ := div_pos (mul_pos hw₀ hX') ha
  have h₂ := div_pos (mul_pos hw₀ hY') ha
  have hv := Real.rpow_pos_of_pos (mul_pos hX hY) w
  have hconst : 0 ≤ factor w ε K₀ L₀ K L := by
    have hcc : 0 < c w := mul_pos (Real.rpow_pos_of_pos hw₀ _)
      (Real.rpow_pos_of_pos (sub_pos.mpr hw') _)
    unfold factor
    dsimp only
    positivity
  have ht : ∀ᵐ u ∂W, dens (surface C) W u ≤
      factor w ε K₀ L₀ K L * min (dens (surface K) W u) (dens (surface L) W u) := by
    filter_upwards [h.density_lower hj hw hw' hε hc hin.1 hin.2 W,
      h.swap.density_lower hj hw hw' hε hc.symm hin.2 hin.1 W,
      surface_root hj hin.1 hin.2 W hK hL hD,dens_add μ ν W] with u hx hy hd he
    have hsym : ratio w ε L₀ K₀ L K = ratio w ε K₀ L₀ K L := by
      rw [ratio,ratio,T_swap,add_comm L K]
    have hsym' : prefactor w ε L K = prefactor w ε K L := by
      rw [prefactor,prefactor,mul_comm (v L)]
    rw [hsym,hsym',add_comm L K,mul_comm (v L)] at hy
    have hs : (v K*v L)^w * dens (surface C) W u =
        (v K*v L)^w * dens μ W u + (v K*v L)^w * dens ν W u := by
      rw [surface_eq hn hc.inside,hc.split,he,mul_add]
    have hb := density_bound hj hw hw' h₁ h₂ (inv_pos.mpr hr)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      (mul_nonneg hv.le ENNReal.toReal_nonneg) (mul_nonneg hv.le ENNReal.toReal_nonneg) hs hx hy hd
    unfold factor
    dsimp only
    rw [div_mul_eq_mul_div,le_div_iff₀' hv]
    exact hb
  exact ⟨density_to_measure hC hK hconst (ht.mono fun _ hu =>
    hu.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hconst)),
    density_to_measure hC hL hconst (ht.mono fun _ hu =>
    hu.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hconst))⟩

end Dar.Perturbed
