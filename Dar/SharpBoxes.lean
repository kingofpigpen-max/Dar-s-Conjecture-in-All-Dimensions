module

public import Dar.Boxes
public import Dar.SetPerimeter

@[expose] public section

/-!
# Unit-volume boxes for the sharpness estimates

Stretch a unit cube by a factor of x^k in the first j directions
and shorten its other k edges by x^j. The whole volume polynomial
of the pair is a product of two binomials. Its linear term gives
the anisotropic perimeter.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar
open Boxes

variable {n j k : ℕ}

private theorem scale_box {a : Space n} {t : ℝ} (ht : 0 < t) :
    t • box 0 a = box 0 (t • a) := by
  simp only [box,zero_add]
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨fun i => mul_nonneg ht.le (hy.1 i),
      fun i => mul_le_mul_of_nonneg_left (hy.2 i) ht.le⟩
  · intro hz
    refine ⟨t⁻¹ • z,⟨fun i => mul_nonneg (inv_pos.mpr ht).le (hz.1 i),?_⟩,
      smul_inv_smul₀ ht.ne' z⟩
    intro i
    exact (inv_mul_le_iff₀ ht).mpr (hz.2 i)

private theorem unit_box_deriv (a b : ℝ) (j k : ℕ) :
    HasDerivAt (fun t : ℝ => (1+t*a)^j * (1+t*b)^k)
      ((j:ℝ)*a + (k:ℝ)*b) 0 := by
  have hd (c : ℝ) (m : ℕ) : HasDerivAt (fun t : ℝ => (1+t*c)^m) ((m:ℝ)*c) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const c).const_add (1:ℝ)).fun_pow m
  simpa using (hd a j).fun_mul (hd b k)

/-- The equal-volume examples, with their maximum overlap, total volume
and first variation computed in the ambient coordinates. -/
theorem sharp_boxes (_hj : 0 < j) (_hk : 0 < k) (hn : n = j+k)
    {x : ℝ} (hx : 1 ≤ x) :
    ∃ P : Bodies n, volume.real P.K = 1 ∧ volume.real P.L = 1 ∧
      P.M = (x^(j*k))⁻¹ ∧ volume.real (P.K + P.L) = (1 + x^k)^j * (1 + (x^j)⁻¹)^k ∧
      anisotropicPerimeter P.K P.L = (j:ℝ)*x^k + (k:ℝ)*(x^j)⁻¹ := by
  subst n
  have hx' : 0 < x := zero_lt_one.trans_le hx
  let a : Space (j+k) := fun _ => 1
  let b : Space (j+k) := Fin.append (fun _ : Fin j => x^k) (fun _ : Fin k => (x^j)⁻¹)
  have ha : ∀ i, 0 < a i := fun _ => one_pos
  have hb : ∀ i, 0 < b i := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [b, Fin.append_left]
      positivity
    · simp only [b, Fin.append_right]
      positivity
  let P := pair 0 0 ha hb
  have hu : volume.real P.K = 1 := by
    change volume.real (box 0 a) = 1
    rw [volume_box 0 ha]
    simp [a]
  have hL : volume.real P.L = 1 := by
    change volume.real (box 0 b) = 1
    rw [volume_box 0 hb,Fin.prod_univ_add]
    simp only [b, Fin.append_left, Fin.append_right, Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,inv_pow,← pow_mul,Nat.mul_comm k j]
    exact mul_inv_cancel₀ (pow_ne_zero _ hx'.ne')
  have hv (t : ℝ) (ht : 0 ≤ t) :
      volume.real (P.K + t • P.L) = (1+t*x^k)^j * (1+t*(x^j)⁻¹)^k := by
    rcases ht.eq_or_lt with rfl | ht
    · rw [zero_smul_set (P.intL.mono interior_subset),add_zero,hu]
      simp
    have hp : ∀ i, 0 < (t • b) i := fun i => mul_pos ht (hb i)
    have hs : ∀ i, 0 < (a + t • b) i := fun i => add_pos (ha i) (hp i)
    change volume.real (box 0 a + t • box 0 b) = _
    rw [scale_box ht,sum_box 0 0 ha hp,volume_box _ hs,Fin.prod_univ_add]
    simp [a,b]
  refine ⟨P,hu,hL,?_,?_,?_⟩
  · change (∏ i, min (a i) (b i)) = _
    have ha' : 1 ≤ x^k := one_le_pow₀ hx
    have hb' : (x^j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx)
    rw [Fin.prod_univ_add]
    simp only [a,b,Fin.append_left,Fin.append_right,min_eq_left ha',min_eq_right hb',
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_pow,one_mul,inv_pow,pow_mul]
  · simpa using hv 1 zero_le_one
  · have hd := (unit_box_deriv (x^k) (x^j)⁻¹ j k).hasDerivWithinAt (s:=Ici 0)
    exact (hd.congr hv (hv 0 le_rfl)).derivWithin (uniqueDiffWithinAt_Ici 0)

end Dar
