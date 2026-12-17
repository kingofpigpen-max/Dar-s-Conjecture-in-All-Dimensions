module

public import Dar.AreaComparison

@[expose] public section

/-!
# First variation of the surface area measure

On a fixed Borel set, vary the arguments of the mixed area measure
one at a time. Each new argument contributes the same first-order
term by symmetry. Thus comparison of the surface area measures of C
and K gives a corresponding lower bound for S(C[j-1], K).
-/

open MeasureTheory Filter Set Convex ConvexBody
open scoped Topology ENNReal Pointwise

namespace Dar
open Competitor

variable {j : ℕ}
namespace MixedAreaBound

private noncomputable def vary (K : ConvexBody (E (j+1))) (I : Finset (Fin j))
    (X : Fin j → ConvexBody (E (j+1))) (t : ℝ) :=
  fun k => if k ∈ I then X k + t • K else X k

private theorem vary_empty (K : ConvexBody (E (j+1))) (X : Fin j → ConvexBody (E (j+1)))
    (t : ℝ) : vary K ∅ X t = X := by
  funext i
  simp [vary]

private theorem vary_univ (K : ConvexBody (E (j+1))) (X : Fin j → ConvexBody (E (j+1)))
    (t : ℝ) : vary K Finset.univ X t = fun i => X i + t • K := by
  funext i
  simp [vary]

private theorem one_step (K : ConvexBody (E (j+1))) (I : Finset (Fin j))
    (X : Fin j → ConvexBody (E (j+1))) {i : Fin j} (hi : i ∉ I)
    {t : ℝ} (ht : 0 ≤ t) (s : Set (U (j+1))) :
    (mixedSurfaceAreaMeasure (vary K (insert i I) X t)).real s =
      (mixedSurfaceAreaMeasure (vary K I X t)).real s +
      t * (mixedSurfaceAreaMeasure (vary K I (Function.update X i K) t)).real s := by
  let Y := vary K I X t
  have hy : vary K (insert i I) X t = Function.update Y i (Y i + t • K) := by
    funext k
    by_cases hk : k = i
    · simp [hk, Y, vary, hi]
    simp [Y, vary, hk]
  have hm : vary K I (Function.update X i K) t = Function.update Y i K := by
    funext k
    by_cases hk : k = i
    · simp [hk, vary, hi]
    simp [Y, vary, hk]
  have he := mixedSurfaceAreaMeasure_update_smul (Function.update Y i K) i ht
  rw [Function.update_self, Function.update_idem] at he
  rw [hy, hm, mixedSurfaceAreaMeasure_update_add, Function.update_eq_self, he]
  have : IsFiniteMeasure (ENNReal.ofReal t • mixedSurfaceAreaMeasure (Function.update Y i K)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [measureReal_add_apply]
  simp only [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]
  rfl

private theorem tendsto_vary (K : ConvexBody (E (j+1))) (I : Finset (Fin j))
    (X : Fin j → ConvexBody (E (j+1))) (s : Set (U (j+1))) :
    Tendsto (fun t => (mixedSurfaceAreaMeasure (vary K I X t)).real s)
      (𝓝[>] (0 : ℝ)) (𝓝 ((mixedSurfaceAreaMeasure X).real s)) := by
  induction I using Finset.induction_on generalizing X with
  | empty => simp [vary_empty]
  | @insert i I hi ih =>
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hl := (ih X).add (ht.mul (ih (Function.update X i K)))
    rw [zero_mul, add_zero] at hl
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (one_step K I X hi (le_of_lt ht) s).symm

private theorem permute (C K : ConvexBody (E (j+1))) (i q : Fin j) :
    mixedSurfaceAreaMeasure (Function.update (fun _ => C) i K) =
      mixedSurfaceAreaMeasure (Function.update (fun _ => C) q K) := by
  rw [← mixedSurfaceAreaMeasure_comp_equiv (Function.update (fun _ => C) q K)
    (Equiv.swap i q)]
  congr 1
  funext k
  have h : Equiv.swap i q k = q ↔ k = i := by
    exact ⟨fun e => (Equiv.swap i q).injective (e.trans (Equiv.swap_apply_left i q).symm),
      fun e => e ▸ Equiv.swap_apply_left i q⟩
  simp [Function.update_apply, h]

private theorem slope_vary (C K : ConvexBody (E (j+1))) (q : Fin j) (I : Finset (Fin j))
    (s : Set (U (j+1))) :
    Tendsto (fun t =>
      ((mixedSurfaceAreaMeasure (vary K I (fun _ => C) t)).real s -
       (mixedSurfaceAreaMeasure (fun _ => C)).real s) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ((I.card : ℝ) *
        (mixedSurfaceAreaMeasure (Function.update (fun _ => C) q K)).real s)) := by
  induction I using Finset.induction_on with
  | empty => simp [vary_empty]
  | @insert i I hi ih =>
    have hl := ih.add (tendsto_vary K I (Function.update (fun _ => C) i K) s)
    rw [permute C K i q] at hl
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [one_step K I _ hi ht'.le]
    field_simp
    ring

end MixedAreaBound

open MixedAreaBound

/-- The right derivative on every Borel set, with no smoothness assumption. -/
theorem surface_area_slope (C K : ConvexBody (E (j+1))) (q : Fin j) (s : Set (U (j+1))) :
    Tendsto (fun t : ℝ =>
      ((areaMeasure j (C + t • K)).real s - (areaMeasure j C).real s) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ((j : ℝ) *
        (mixedSurfaceAreaMeasure (Function.update (fun _ => C) q K)).real s)) := by
  simp_rw [areaMeasure_eq_mixedSurfaceAreaMeasure]
  simpa [vary_univ] using slope_vary C K q Finset.univ s

namespace MixedAreaBound

variable {α : Type*} [MeasurableSpace α]

private theorem real_scale {X Y : Measure α} [IsFiniteMeasure Y] {r : ℝ} (hr : 0 ≤ r)
    (h : ENNReal.ofReal r • X ≤ Y) (s : Set α) : r * X.real s ≤ Y.real s := by
  have he := ENNReal.toReal_mono (measure_ne_top Y s) (h s)
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr] at he
  exact he

private theorem comparison {X Y T Z : Measure α}
    [IsFiniteMeasure X] [IsFiniteMeasure Y] [IsFiniteMeasure T] [IsFiniteMeasure Z]
    (hj : 1 ≤ j) (hx : X ≪ Z) (hy : Y ≪ Z) (ht : T ≪ Z)
    (hd : ∀ᵐ u ∂Z, ((X.rnDeriv Z u).toReal ^ (j : ℝ)⁻¹ +
      (Y.rnDeriv Z u).toReal ^ (j : ℝ)⁻¹) ^ j ≤ (T.rnDeriv Z u).toReal)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ s, r ^ j * X.real s ≤ Y.real s)
    (s : Set α) : (1+r) ^ j * X.real s ≤ T.real s := by
  have hi (A : Measure α) [IsFiniteMeasure A] :
      Integrable (fun u => (A.rnDeriv Z u).toReal) Z :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top A _))
  have hu : ∀ᵐ u ∂Z, r ^ j * (X.rnDeriv Z u).toReal ≤ (Y.rnDeriv Z u).toReal := by
    apply ae_le_of_forall_setIntegral_le ((hi X).const_mul (r ^ j)) (hi Y)
    intro a _ _
    rw [integral_const_mul, Measure.setIntegral_toReal_rnDeriv hx a,
      Measure.setIntegral_toReal_rnDeriv hy a]
    exact hb a
  have hu' : ∀ᵐ u ∂Z, (1+r) ^ j * (X.rnDeriv Z u).toReal ≤ (T.rnDeriv Z u).toReal := by
    filter_upwards [hu, hd] with u hu hd
    have hn : j ≠ 0 := by omega
    have he := Real.rpow_le_rpow (by positivity) hu (inv_nonneg.mpr (Nat.cast_nonneg j))
    rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg, Real.pow_rpow_inv_natCast hr hn] at he
    apply le_trans _ hd
    have hp := pow_le_pow_left₀ (by positivity)
      (add_le_add_right he ((X.rnDeriv Z u).toReal ^ (j : ℝ)⁻¹)) j
    rwa [← one_add_mul, mul_pow, Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hn] at hp
  have h := integral_mono_ae (((hi X).const_mul ((1+r)^j)).restrict (s := s))
    ((hi T).restrict (s := s)) (ae_restrict_of_ae hu')
  rwa [integral_const_mul, Measure.setIntegral_toReal_rnDeriv hx s,
    Measure.setIntegral_toReal_rnDeriv ht s] at h

end MixedAreaBound

variable {C K : ConvexBody (E (j+1))}

local instance (X : ConvexBody (E (j+1))) : IsFiniteMeasure (area X) :=
  isFiniteMeasure_lpSurfaceAreaMeasure 1 X

/-- If the area measure of K dominates that of rC, then the area
measure of C + tK dominates that of (1+tr)C for every t > 0. -/
theorem surface_area_bound (hj : 1 ≤ j)
    (hC : 0 ∈ interior (C : Set (E (j+1)))) (hK : 0 ∈ interior (K : Set (E (j+1))))
    {r : ℝ} (hr : 0 ≤ r) (hb : ENNReal.ofReal (r^j) • area C ≤ area K)
    {t : ℝ} (ht : 0 < t) (s : Set (U (j+1))) :
    (1 + t*r)^j * (areaMeasure j C).real s ≤ (areaMeasure j (C + t • K)).real s := by
  have hL : 0 ∈ interior (↑(t • K) : Set (E (j+1))) := by
    rw [coe_smul, interior_smul₀ ht.ne']
    exact ⟨0, hK, smul_zero _⟩
  have hD : 0 ∈ interior (↑(C + t • K) : Set (E (j+1))) := by
    rw [coe_add]
    exact (interior_maximal (add_subset_add interior_subset interior_subset)
      isOpen_interior.add_right) ⟨0, hC, 0, hL, zero_add _⟩
  let Z := area C + area (t • K) + area (C + t • K)
  have hx : area C ≪ Z := Measure.absolutelyContinuous_of_le
    (Measure.le_add_right (Measure.le_add_right le_rfl))
  have hy : area (t • K) ≪ Z := Measure.absolutelyContinuous_of_le
    (Measure.le_add_right (Measure.le_add_left le_rfl))
  have hz : area (C + t • K) ≪ Z := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have ha : ∀ a, (t*r)^j * (area C).real a ≤ (area (t • K)).real a := by
    intro a
    have he : area (t • K) = ENNReal.ofReal (t^j) • area K := by
      simp only [area, lpSurfaceAreaMeasure_smul _ K ht, E, finrank_euclideanSpace_fin,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast]
    rw [he, mul_pow, mul_assoc, Measure.real, Measure.real, smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ t^j)]
    exact mul_le_mul_of_nonneg_left (real_scale (by positivity) hb a) (by positivity)
  have hc := comparison hj hx hy hz (surface_density hj hC hL Z hx hy hz)
    (mul_nonneg ht.le hr) ha s
  unfold area at hc
  rw [lpSurfaceAreaMeasure_one_eq_areaMeasure (Nat.succ_pos j) C hC,
    lpSurfaceAreaMeasure_one_eq_areaMeasure (Nat.succ_pos j) _ hD] at hc
  exact hc

/-- The mixed area comparison obtained from the linear term at t = 0. -/
theorem mixed_area_bound (hj : 1 ≤ j)
    (hC : 0 ∈ interior (C : Set (E (j+1)))) (hK : 0 ∈ interior (K : Set (E (j+1))))
    {r : ℝ} (hr : 0 ≤ r) (hb : ENNReal.ofReal (r^j) • area C ≤ area K) (q : Fin j) :
    ENNReal.ofReal r • area C ≤
      mixedSurfaceAreaMeasure (Function.update (fun _ : Fin j => C) q K) := by
  apply Measure.le_iff.mpr
  intro s _
  rw [smul_apply, smul_eq_mul]
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (measure_ne_top _ _)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr, area,
    lpSurfaceAreaMeasure_one_eq_areaMeasure (Nat.succ_pos j) _ hC]
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j from hj)
  apply le_of_mul_le_mul_left _ hj'
  apply ge_of_tendsto (surface_area_slope C K q s)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hp := one_add_mul_le_pow (show -2 ≤ t*r by linarith [mul_nonneg ht'.le hr]) j
  have hl := le_trans (mul_le_mul_of_nonneg_right hp measureReal_nonneg)
    (surface_area_bound hj hC hK hr hb ht' s)
  apply (le_div_iff₀ ht').mpr
  change (j : ℝ) * (r * (areaMeasure j C).real s) * t ≤
    (areaMeasure j (C + t • K)).real s - (areaMeasure j C).real s
  linarith

/-- At a minimum below one the two area ratios have a common strict
lower bound. The same constant to the power 1/j is a lower bound for
the mixed area ratios. -/
theorem Competitor.Position.mixed_area_comparison {L : ConvexBody (E (j+1))}
    {w : ℝ} {P : Bodies (j+1)} (pos : Position P K L C)
    (hj : 1 ≤ j) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w (j+1) P) (hd : (model.data w).D (j+1) < 1) :
    ∃ r : ℝ, 1 < r ∧ ENNReal.ofReal (r^j) • area C ≤ area K ∧
      ENNReal.ofReal (r^j) • area C ≤ area L ∧ ∀ q : Fin j,
      ENNReal.ofReal r • area C ≤ mixedSurfaceAreaMeasure (Function.update (fun _ => C) q K) ∧
      ENNReal.ofReal r • area C ≤ mixedSurfaceAreaMeasure (Function.update (fun _ => C) q L) := by
  let c := (model.data w).D (j+1) ^ (1 / (2*w - 1))
  let r := c⁻¹ ^ (j : ℝ)⁻¹
  have hb := model.best_bounds hw hw' (Nat.succ_pos j)
  have hd₀ := hb.1.trans_le hb.2.1
  have hc : 0 < c := Real.rpow_pos_of_pos hd₀ _
  have hc' : c < 1 := Real.rpow_lt_one hd₀.le hd (div_pos one_pos (by linarith))
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j from hj)
  have hr : 1 < r := Real.one_lt_rpow ((one_lt_inv₀ hc).mpr hc') (inv_pos.mpr hj')
  have hs (X : ConvexBody (E (j+1))) (h : area C ≤ ENNReal.ofReal c • area X) :
      ENNReal.ofReal (r^j) • area C ≤ area X := by
    apply Measure.le_iff.mpr
    intro s _
    have he : r ^ j = c⁻¹ := Real.rpow_inv_natCast_pow (inv_nonneg.mpr hc.le) (by omega)
    have hm := mul_le_mul_of_nonneg_left (h s) (show 0 ≤ ENNReal.ofReal c⁻¹ from zero_le)
    rw [smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
      inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul] at hm
    rwa [he, smul_apply, smul_eq_mul]
  obtain ⟨ha, hb⟩ := pos.area_comparison hj hw hw' hp
  have hK := hs K ha
  have hL := hs L hb
  have hi := pos.inside
  rw [pos.inter, interior_inter] at hi
  exact ⟨r, hr, hK, hL, fun q =>
    ⟨mixed_area_bound hj pos.inside hi.1 (zero_le_one.trans hr.le) hK q,
     mixed_area_bound hj pos.inside hi.2 (zero_le_one.trans hr.le) hL q⟩⟩

end Dar
