module

public import Dar.PerturbedCompact
public import Dar.PerturbedBridge

@[expose] public section

/-!
# Attainment of the perturbed minimum

Normalize the maximum intersection to one throughout. On a sublevel
of the quotient, the coarse inequality bounds the product of the two
volume radii. For each positive perturbation this also bounds the
penalty. A single compact set then meets every translation class on
the sublevel.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped Pointwise

namespace Dar.Perturbed
open Competitor

variable {n : ℕ} {K₀ L₀ K L : ConvexBody (E n)} {w ε B : ℝ}

theorem c_pos (hw : 1/2 < w) (hw' : w < 1) : 0 < c w :=
  mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)

theorem Normalized.product_pos (h : Normalized K L) : 0 < v K * v L :=
  mul_pos (v_pos h.left) (v_pos h.right)

theorem Normalized.sum_pos (h : Normalized K L) (hn : 0 < n) : 0 < v (K+L) :=
  h.product_pos.trans_le (h.coarse hn)

theorem Normalized.self_T (h : Normalized K L) (hn : 2 ≤ n) (w ε : ℝ) :
    T w ε K L K L 1 = (v K * v L) ^ w := by
  rw [T,Real.one_rpow,mul_one,J_self hn h.left h.right,mul_zero,sub_zero]

theorem Normalized.self_pos (h : Normalized K L) (hn : 2 ≤ n) (w ε : ℝ) :
    0 < T w ε K L K L 1 := by
  rw [h.self_T hn]
  exact Real.rpow_pos_of_pos h.product_pos _

/-- Clear the denominator to describe the sublevel by a closed condition. -/
structure Sublevel (w ε B : ℝ) (K₀ L₀ K L : ConvexBody (E n)) : Prop
    extends Normalized K L where
  bound : v (Z ε (K+L)) ≤ B * T w ε K₀ L₀ K L 1

theorem Sublevel.positive (h : Sublevel w ε B K₀ L₀ K L) (hn : 0 < n) (hB : 0 < B) :
    0 < T w ε K₀ L₀ K L 1 :=
  pos_of_mul_pos_right (((h.toNormalized.sum_pos hn).trans_le (v_le_Z _ _)).trans_le h.bound) hB.le

theorem Sublevel.vadd (h : Sublevel w ε B K₀ L₀ K L) (x : E n) :
    Sublevel w ε B K₀ L₀ (x +ᵥ K) (x +ᵥ L) := by
  refine ⟨h.toNormalized.vadd x,?_⟩
  rw [Selection.sum_translate,Z_vadd,v_vadd,T_vadd]
  exact h.bound

theorem sublevel_iff (hw : 1/2 < w) (hw' : w < 1) (h : Normalized K L)
    (ht : 0 < T w ε K₀ L₀ K L 1) :
    Sublevel w ε B K₀ L₀ K L ↔ quotient w ε K₀ L₀ K L 1 ≤ c w * B := by
  rw [quotient,div_le_iff₀ ht,mul_assoc, mul_le_mul_iff_right₀ (c_pos hw hw')]
  exact ⟨fun hs => hs.bound,fun hb => ⟨h,hb⟩⟩

theorem T_le (hn : 2 ≤ n) (h₀ : Normalized K₀ L₀) (hε : 0 ≤ ε)
    (w : ℝ) (K L : ConvexBody (E n)) :
    T w ε K₀ L₀ K L 1 ≤ (v K * v L) ^ w := by
  rw [T,Real.one_rpow,mul_one]
  exact sub_le_self _ (mul_nonneg hε (J_nonneg hn h₀.left h₀.right K L))

theorem Sublevel.product_le (h : Sublevel w ε B K₀ L₀ K L)
    (hn : 2 ≤ n) (hw' : w < 1) (h₀ : Normalized K₀ L₀) (hε : 0 ≤ ε) (hB : 0 < B) :
    v K * v L ≤ B ^ (1-w)⁻¹ := by
  have hpos := h.toNormalized.product_pos
  rw [Real.le_rpow_inv_iff_of_pos hpos.le hB.le (sub_pos.mpr hw'),
    Real.rpow_sub hpos,Real.rpow_one,div_le_iff₀ (Real.rpow_pos_of_pos hpos w)]
  exact (h.toNormalized.coarse (by omega)).trans ((v_le_Z ε _).trans
    (h.bound.trans (mul_le_mul_of_nonneg_left (T_le hn h₀ hε _ _ _) hB.le)))

theorem Sublevel.compact (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (h₀ : Normalized K₀ L₀) (hε : 0 < ε) (hB : 0 < B) :
    ∃ S : Set (ConvexBody (E n) × ConvexBody (E n)), IsCompact S ∧
      ∀ K L : ConvexBody (E n), Sublevel w ε B K₀ L₀ K L →
        ∃ z : E n, (z +ᵥ K,z +ᵥ L) ∈ S := by
  let M := B ^ (1-w)⁻¹
  obtain ⟨S,hS,hs⟩ := common_compact (by omega) h₀.left h₀.right (M ^ w / ε + 2 * Real.sqrt M)
  refine ⟨S,hS,?_⟩
  intro K L h
  have hM : v K * v L ≤ M := h.product_le hn hw' h₀ hε.le hB
  have ht := h.positive (by omega) hB
  rw [T,Real.one_rpow,mul_one] at ht
  apply hs K L h.toNormalized
  exact add_le_add ((le_div_iff₀' hε).mpr ((sub_pos.mp ht).le.trans
    (Real.rpow_le_rpow h.toNormalized.product_pos.le hM (by linarith))))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM) (by norm_num))

theorem continuous_numerator (ε : ℝ) :
    Continuous fun p : ConvexBody (E n) × ConvexBody (E n) => v (Z ε (p.1+p.2)) :=
  continuous_v.comp (continuous_Z.comp
    (continuous_const.prodMk (continuous_fst.add continuous_snd)))

theorem continuous_denominator (hw : 0 ≤ w) (ε : ℝ) (K₀ L₀ : ConvexBody (E n)) :
    Continuous fun p : ConvexBody (E n) × ConvexBody (E n) => T w ε K₀ L₀ p.1 p.2 1 := by
  have h₁ := (continuous_v (n := n)).comp (continuous_fst (Y := ConvexBody (E n)))
  have h₂ := (continuous_v (n := n)).comp (continuous_snd (X := ConvexBody (E n)))
  exact (((h₁.mul h₂).rpow_const fun _ => Or.inr hw).mul continuous_const).sub
    (continuous_const.mul (continuous_J K₀ L₀))

/-- The assertion holds for every positive parameter. No optimality
assumption on the reference pair is needed for attainment. -/
theorem exists_minimizer (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (h₀ : Normalized K₀ L₀) (hε : 0 < ε) :
    ∃ K L : ConvexBody (E n), Minimizer w ε K₀ L₀ K L := by
  have hp : 0 < n := by omega
  let B := v (Z ε (K₀ + L₀)) / T w ε K₀ L₀ K₀ L₀ 1
  have ht₀ := h₀.self_pos hn w ε
  have hB : 0 < B := div_pos ((h₀.sum_pos hp).trans_le (v_le_Z ε _)) ht₀
  have hs₀ : Sublevel w ε B K₀ L₀ K₀ L₀ :=
    ⟨h₀,le_of_eq (div_mul_cancel₀ _ ht₀.ne').symm⟩
  obtain ⟨S,hS,hs⟩ := Sublevel.compact hn hw hw' h₀ hε hB
  let D := S ∩ {p | Sublevel w ε B K₀ L₀ p.1 p.2}
  have hnum := continuous_numerator (n := n) ε
  have hden := continuous_denominator (show 0 ≤ w by linarith) ε K₀ L₀
  have hd : IsCompact D := by
    refine hS.inter_right ?_
    have he : {p | Sublevel w ε B K₀ L₀ p.1 p.2} =
        {p : ConvexBody (E n) × ConvexBody (E n) | Normalized p.1 p.2} ∩
          {p | v (Z ε (p.1+p.2)) ≤ B * T w ε K₀ L₀ p.1 p.2 1} := by
      ext p
      exact ⟨fun h => ⟨h.toNormalized,h.bound⟩,fun h => ⟨h.1,h.2⟩⟩
    rw [he]
    exact closed_normalized.inter (isClosed_le hnum (continuous_const.mul hden))
  have hne : D.Nonempty := by
    obtain ⟨z,hz⟩ := hs _ _ hs₀
    exact ⟨_,hz,hs₀.vadd z⟩
  have hc : ContinuousOn (fun p => quotient w ε K₀ L₀ p.1 p.2 1) D :=
    (continuous_const.mul hnum).continuousOn.div hden.continuousOn fun p h =>
      (Sublevel.positive h.2 hp hB).ne'
  obtain ⟨⟨K,L⟩,hmem,hmin⟩ := hd.exists_isMinOn hne hc
  have h : Sublevel w ε B K₀ L₀ K L := hmem.2
  have ht := h.positive hp hB
  refine ⟨K,L,⟨h.toNormalized,ht,?_⟩⟩
  intro X Y hXY ht'
  by_cases hl : Sublevel w ε B K₀ L₀ X Y
  · obtain ⟨z,hz⟩ := hs X Y hl
    have hu : (z +ᵥ X,z +ᵥ Y) ∈ D := ⟨hz,hl.vadd z⟩
    exact (hmin hu).trans_eq (quotient_vadd _ _ _ _ _ _ _ _ _)
  · exact ((sublevel_iff hw hw' h.toNormalized ht).mp h).trans
      (le_of_not_ge (mt (sublevel_iff hw hw' hXY ht').mpr hl))

end Dar.Perturbed
