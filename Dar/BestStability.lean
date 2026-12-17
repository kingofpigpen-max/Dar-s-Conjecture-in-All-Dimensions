module

public import Dar.Conjecture
public import Dar.SharpBoxes
public import Dar.SharpRatio

@[expose] public section

/-!
# Best constants in quantitative stability

Use the full family of volume ratios in both definitions. The
two lower bounds already follow from testing on unit-volume pairs.
-/

open MeasureTheory Set
open scoped Pointwise symmDiff

namespace Dar

variable {n : ℕ}

/-- The minimum relative asymmetry after matching the two volumes. -/
def IsAsymmetry (P : Bodies n) (A : ℝ) : Prop :=
  let a := radius volume n P.K
  let b := radius volume n P.L
  IsLeast (range fun z => volume.real (P.K ∆ shift z ((a / b) • P.L)) /
    volume.real P.K) A

/-- Admissibility in the squared Figalli–Maggi–Pratelli estimate. -/
def BrunnConstant (n : ℕ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ (P : Bodies n) (A : ℝ), IsAsymmetry P A →
    let a := radius volume n P.K
    let b := radius volume n P.L
    let β := radius volume n (P.K + P.L) / (a + b) - 1
    let σ := max (volume.real P.K / volume.real P.L) (volume.real P.L / volume.real P.K)
    A^2 ≤ B * (β * σ ^ (n : ℝ)⁻¹)

/-- Admissibility in the squared anisotropic perimeter estimate. -/
def WulffConstant (n : ℕ) (W : ℝ) : Prop :=
  0 ≤ W ∧ ∀ (P : Bodies n) (A : ℝ), IsAsymmetry P A →
    let a := radius volume n P.K
    let b := radius volume n P.L
    A^2 ≤ W * (anisotropicPerimeter P.K P.L / ((n:ℝ)*a^(n-1)*b) - 1)

theorem unit_asymmetry (P : Bodies n) (hK : volume.real P.K = 1)
    (hL : volume.real P.L = 1) : IsAsymmetry P (2*(1-P.M)) := by
  have h := least_asymmetry P.compactK.measurableSet P.compactL.measurableSet
    ((ENNReal.toReal_eq_one_iff _).mp hK) ((ENNReal.toReal_eq_one_iff _).mp hL) P.maximum
  simpa only [IsAsymmetry,radius,hK,hL,Real.one_rpow,div_one,one_smul] using h

theorem brunn_upper (hn : 2 ≤ n) : BrunnConstant n (8*(n:ℝ)^2) := by
  refine ⟨by positivity,?_⟩
  intro P A hA
  obtain ⟨A',hmin,h₁,h₂,hb⟩ := fmp_for_sets hn P.K P.L P.compactK P.compactL
    P.convexK P.convexL P.intK P.intL
  obtain rfl := IsLeast.unique hmin hA
  obtain ⟨z,hz⟩ := hmin.1
  have ha : 0 ≤ A' := hz ▸ div_nonneg measureReal_nonneg measureReal_nonneg
  have h := pow_le_pow_left₀ ha hb 2
  let β := radius volume n (P.K + P.L) / (radius volume n P.K + radius volume n P.L) - 1
  let σ := max (volume.real P.K / volume.real P.L) (volume.real P.L / volume.real P.K)
  have hβ : 0 ≤ β := by
    have hs : 0 ≤ σ := le_max_of_le_left (div_nonneg measureReal_nonneg measureReal_nonneg)
    exact le_trans (by positivity) (h₂.trans h₁)
  have hs : 0 ≤ σ := le_max_of_le_left (div_nonneg measureReal_nonneg measureReal_nonneg)
  change A'^2 ≤ 8*(n:ℝ)^2 * (β * σ ^ (n : ℝ)⁻¹)
  refine h.trans_eq ?_
  change (2 * Real.sqrt 2 * (n : ℝ) * Real.sqrt (β * σ ^ (n : ℝ)⁻¹))^2 = _
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem wulff_upper (hn : 2 ≤ n) :
    WulffConstant n (4*(n:ℝ)^2*(1 - 1 / (2:ℝ)^(n-1))) := by
  have hc : 0 < 1 - 1 / (2:ℝ)^(n-1) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr
      (one_lt_pow₀ (by norm_num) (by omega)))
  refine ⟨by positivity,?_⟩
  intro P A hA
  obtain ⟨A',hmin,h₁,h₂⟩ := wulff_for_sets hn P.K P.L P.compactK P.compactL
    P.convexK P.convexL P.intK P.intL
  obtain rfl := IsLeast.unique hmin hA
  exact (div_le_iff₀' (by positivity)).mp (h₂.trans h₁)

/-- The lower bound for a split into blocks of sizes j and k. -/
theorem brunn_lower {j k : ℕ} (hj : 0 < j) (hk : 0 < k) (hn : n = j+k)
    {B : ℝ} (hB : BrunnConstant n B) : 32*(j:ℝ)*k ≤ B := by
  have hpos : 0 < n := by omega
  have hp : 0 < (n:ℝ) := by positivity
  rw [← div_mul_cancel₀ B hp.ne']
  apply sharp_volume_ratio hj hk hn
  intro x hx
  obtain ⟨P,hK,hL,hM,hV,_⟩ := sharp_boxes hj hk hn hx
  have h := hB.2 P _ (unit_asymmetry P hK hL)
  dsimp only [radius] at h
  rw [hM,hK,hL,div_one,max_self,Real.one_rpow,one_add_one_eq_two,mul_one] at h
  apply h.trans
  let d := volume.real (P.K + P.L) ^ (n:ℝ)⁻¹ / 2
  have hd : 0 ≤ d := div_nonneg (Real.rpow_nonneg measureReal_nonneg _) (by norm_num)
  have hd' : d^n = ((1+x^k)/2)^j * ((1+(x^j)⁻¹)/2)^k := by
    unfold d
    rw [div_pow,Real.rpow_inv_natCast_pow P.posSum.le hpos.ne',
      hV,div_pow,div_pow,div_mul_div_comm,←pow_add,← hn]
  have hlin := one_add_mul_le_pow (show -2 ≤ d-1 by linarith) n
  rw [show 1+(d-1)=d by ring,hd'] at hlin
  change B * (d-1) ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hlin hB.1]

theorem wulff_lower {j k : ℕ} (hj : 0 < j) (hk : 0 < k) (hn : n = j+k)
    {W : ℝ} (hW : WulffConstant n W) : 8*(j:ℝ)*k ≤ W := by
  apply sharp_perimeter_ratio hj hk hn
  intro x hx
  obtain ⟨P,hK,hL,hM,_,hP⟩ := sharp_boxes hj hk hn hx
  have h := hW.2 P _ (unit_asymmetry P hK hL)
  dsimp only [radius] at h
  rwa [hM,hK,hL,Real.one_rpow,one_pow,mul_one,mul_one,hP] at h

private theorem half_split (hn : 2 ≤ n) :
    ∃ j k : ℕ, 0 < j ∧ 0 < k ∧ n = j+k ∧ n^2 / 4 = j*k := by
  obtain ⟨j,hj⟩ | ⟨j,hj⟩ := Nat.even_or_odd n
  · refine ⟨j,j,by omega,by omega,hj,Nat.div_eq_of_lt_le ?_ ?_⟩ <;> rw [hj] <;> nlinarith
  · refine ⟨j,j+1,by omega,by omega,by omega,Nat.div_eq_of_lt_le ?_ ?_⟩ <;> rw [hj] <;> nlinarith

/-- Corollary 1.7. Here the division inside the cast is natural division. -/
theorem best_stability_constants (hn : 2 ≤ n) :
    ∃ B W : ℝ, IsLeast {b | BrunnConstant n b} B ∧ IsLeast {w | WulffConstant n w} W ∧
      32*((n^2 / 4 : ℕ) : ℝ) ≤ B ∧ B ≤ 8*(n:ℝ)^2 ∧
      8*((n^2 / 4 : ℕ) : ℝ) ≤ W ∧ W ≤ 4*(n:ℝ)^2*(1 - 1/(2:ℝ)^(n-1)) := by
  obtain ⟨j,k,hj,hk,he,hd⟩ := half_split hn
  have closedB : IsClosed {b | BrunnConstant n b} := by
    simp only [BrunnConstant,ofPred_and,ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun P => isClosed_iInter fun A =>
      isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.mul continuous_const))
  have closedW : IsClosed {w | WulffConstant n w} := by
    simp only [WulffConstant,ofPred_and,ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun P => isClosed_iInter fun A =>
      isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.mul continuous_const))
  have hB := closedB.isLeast_csInf ⟨_,brunn_upper hn⟩ ⟨0,fun _ h => h.1⟩
  have hW := closedW.isLeast_csInf ⟨_,wulff_upper hn⟩ ⟨0,fun _ h => h.1⟩
  refine ⟨_,_,hB,hW,?_,hB.2 (brunn_upper hn),?_,hW.2 (wulff_upper hn)⟩
  · rw [hd,Nat.cast_mul,← mul_assoc]
    exact brunn_lower hj hk he hB.1
  · rw [hd,Nat.cast_mul,← mul_assoc]
    exact wulff_lower hj hk he hW.1

/-- In even dimensions the squared Brunn–Minkowski constant is exact. -/
theorem brunn_even (hn : 2 ≤ n) (he : Even n) :
    IsLeast {b | BrunnConstant n b} (8*(n:ℝ)^2) := by
  refine ⟨brunn_upper hn,?_⟩
  intro B hB
  obtain ⟨j,hj⟩ := he
  have h := brunn_lower (by omega : 0 < j) (by omega : 0 < j) hj hB
  rw [hj,Nat.cast_add]
  linarith only [h]

/-- The planar perimeter constant. -/
theorem wulff_plane : IsLeast {w | WulffConstant 2 w} 8 := by
  constructor
  · have h := wulff_upper (n := 2) le_rfl
    norm_num at h
    exact h
  · intro W hW
    have h := wulff_lower (j := 1) (k := 1) (by decide) (by decide) rfl hW
    norm_num at h
    exact h

end Dar
