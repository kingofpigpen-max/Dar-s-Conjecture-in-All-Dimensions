module

public import Dar.Interpolation
public import Dar.FirstVariation
public import Dar.Cuts
public import Dar.PlanarBase
public import Dar.Euler
public import Dar.Index
public import Dar.Scalar
public import Dar.Minimum

@[expose] public section

/-!
# Connecting the geometric inputs to the conclusions

The base in dimension two and the product construction are unconditional.
This file gives the abstract reduction. Dar.Model supplies the section
variations for the concrete model. Dar.Descent proves the line exclusion directly
by parallel strips and gives a reduction to the cap argument alone.
-/

open MeasureTheory Set
open scoped Pointwise symmDiff

namespace Dar

namespace Geometry

variable (G : Geometry)

/-- The integrated contact identities for each projection or facet.
We derive them below from differentiable perturbations of the bodies. -/
def Variation (w : ℝ) : Prop :=
  ∀ j, 2 ≤ j → (G.data w).D (j + 1) < 1 →
    ∀ P : Bodies (j + 1), (G.data w).Minimizer w (j + 1) P →
    ∀ (Q : Bodies j) (H : ℝ), G.sectionPair j P Q H →
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ H = u + v ∧
        volume.real Q.K / (volume.real P.K / w) - (2 * w - 1) * u =
          volume.real (Q.K + Q.L) / volume.real (P.K + P.L) ∧
        volume.real Q.L / (volume.real P.L / w) - (2 * w - 1) * v =
          volume.real (Q.K + Q.L) / volume.real (P.K + P.L)

/-- The geometric input on the two families of perturbed bodies.
This does not assume either Euler–Lagrange identity. -/
def SectionTests (w : ℝ) : Prop :=
  ∀ j, 2 ≤ j → (G.data w).D (j+1) < 1 →
    ∀ P : Bodies (j+1), (G.data w).Minimizer w (j+1) P →
    ∀ (Q : Bodies j) (H : ℝ), G.sectionPair j P Q H →
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ H = u + v ∧
        TestLimit (j+1) (volume.real P.K) (volume.real P.L) P.volumes.sumVol
          (volume.real Q.K) Q.volumes.sumVol u ∧
        TestLimit (j+1) (volume.real P.L) (volume.real P.K) P.volumes.sumVol
          (volume.real Q.L) Q.volumes.sumVol v

theorem variation_of_tests {w : ℝ} (hw : 1 / 2 < w) (hw' : w < 1)
    (ht : G.SectionTests w) : G.Variation w := by
  intro j hj hd P hp Q H hq
  obtain ⟨u, v, hu, hv, hh, h₁, h₂⟩ := ht j hj hd P hp Q H hq
  have hA := P.posM.trans_le P.max_le.1
  have hB := P.posM.trans_le P.max_le.2
  exact ⟨u, v, hu, hv, hh, G.stationary_limit (by omega) hw hw' hp hA hB rfl h₁,
    G.stationary_limit (by omega) hw hw' hp hB hA (mul_comm _ _) h₂⟩

theorem scalar_of_contacts {w : ℝ} (hw : 1 / 2 < w) (hw' : w < 1)
    (h : G.Variation w) : (G.data w).Scalar w := by
  intro j hj hsub P hP Q H hQ
  obtain ⟨u, v, hu, hv, hH, h₁, h₂⟩ := h j hj hsub P hP Q H hQ
  exact scalar_of_variation hw hw' (P.posM.trans_le P.max_le.1)
    (P.posM.trans_le P.max_le.2) Q.posSum P.posSum hu hv hH h₁ h₂

/-- Explicit hypotheses for the conditional proof. -/
structure GeometricInputs : Prop where
  tests : ∀ w : ℝ, 1 / 2 < w → w < 1 → G.SectionTests w
  cuts : ∀ w : ℝ, 1 / 2 < w → w < 1 → G.CutConstruction w
  selection : ∀ w : ℝ, 1 / 2 < w → w < 1 →
    ∃ T : ℕ → Type 1, Nonempty ((G.data w).EulerInputs w T)

theorem rank_one_of_selection (h : G.GeometricInputs) {w : ℝ}
    (hw : 1 / 2 < w) (hw' : w < 1) : (G.data w).RankOneExists w := by
  obtain ⟨T, ⟨I⟩⟩ := h.selection w hw hw'
  exact I.rankOneExists (fun j _ _ => G.exists_minimizer hw hw' (Nat.succ_pos j))

/-- Theorem 1.3 at one weight, without using the planar inequality. -/
theorem dimension_identity {w : ℝ} (hw : 1 / 2 < w) (hw' : w < 1)
    (tests : G.SectionTests w) (cuts : G.CutConstruction w)
    {T : ℕ → Type*} (I : (G.data w).EulerInputs w T) {j : ℕ} (hj : 2 ≤ j) :
    (G.data w).D (j+1) = (G.data w).D j := by
  have hp := G.products w hw hw'
  exact (G.data w).dimension_step hw hw' (G.best hw hw' hp) hp
    (G.scalar_of_contacts hw hw' (G.variation_of_tests hw hw' tests))
    (G.exclusion_of_cuts cuts)
    (I.rankOneExists (fun k _ _ => G.exists_minimizer hw hw' (Nat.succ_pos k))) hj

/-- In dimension two both inequalities for the best constant are unconditional. -/
theorem best_plane {w : ℝ} (hw : 1 / 2 < w) (hw' : w < 1) :
    (G.data w).D 2 = 1 := by
  have p := G.products w hw hw'
  have b := G.best hw hw' p
  exact le_antisymm ((G.data w).best_le_one hw hw' b p (by decide : 1 ≤ 2))
    (b.greatest 2 (by decide) 1 (fun P => (P.bound_iff (by decide)).mp P.planar w hw hw'))

/-- Induct from the verified planar theorem, then optimize the weight. -/
theorem bound_from_inputs (h : G.GeometricInputs) {n : ℕ} (hn : 2 ≤ n) (P : Bodies n) :
    P.Bound := by
  have hi : G.Inputs :=
    ⟨G.products, fun w hw hw' => G.scalar_of_contacts hw hw'
      (G.variation_of_tests hw hw' (h.tests w hw hw')),
      fun w hw hw' => G.exclusion_of_cuts (h.cuts w hw hw'), fun _ hw hw' => G.rank_one_of_selection h hw hw'⟩
  exact G.dar_of_plane hi Bodies.planar hn P

/-- Theorem 1.1 conditional on the geometric hypotheses, by induction
from the planar estimates and then optimization over the weight. -/
theorem dar_of_geometric_inputs (h : G.GeometricInputs)
    {n : ℕ} (hn : 2 ≤ n) (P : Bodies n) :
    P.M ^ (n : ℝ)⁻¹ + (volume.real P.K * volume.real P.L / P.M) ^ (n : ℝ)⁻¹ ≤
      volume.real (P.K + P.L) ^ (n : ℝ)⁻¹ := by
  have hv : 0 ≤ volume.real P.K * volume.real P.L := P.volumes.prod_pos.le
  rw [Real.div_rpow hv P.posM.le]
  exact G.bound_from_inputs h hn P

end Geometry

/-- The convex-body statement with no overlap or sum-volume certificate
in the hypotheses. The conclusion includes a maximizing translation. -/
theorem dar_sets_of_bound {n : ℕ} (bound : ∀ Q : Bodies n, Q.Bound)
    (K L : Set (Space n)) (k : IsCompact K) (l : IsCompact L)
    (ck : Convex ℝ K) (cl : Convex ℝ L) (ik : (interior K).Nonempty)
    (il : (interior L).Nonempty) :
    ∃ z : Space n, let M := volume.real (K ∩ shift z L)
                  0 < M ∧ (∀ y, volume.real (K ∩ shift y L) ≤ M) ∧
                  M ^ (n : ℝ)⁻¹ + (volume.real K * volume.real L / M) ^ (n : ℝ)⁻¹ ≤
                    volume.real (K + L) ^ (n : ℝ)⁻¹ := by
  let P := Bodies.ofSets K L k l ck cl ik il
  obtain ⟨z, hz⟩ := P.maximum.1
  change volume.real (K ∩ shift z L) = P.M at hz
  refine ⟨z, ?_⟩
  dsimp only
  rw [hz]
  refine ⟨P.posM, fun y => P.maximum.2 (mem_range_self y), ?_⟩
  rw [Real.div_rpow (mul_nonneg measureReal_nonneg measureReal_nonneg) P.posM.le]
  exact bound P

/-- The planar theorem for arbitrary compact convex sets with interior. -/
theorem planar_dar_for_sets
    (K L : Set (Space 2)) (k : IsCompact K) (l : IsCompact L)
    (ck : Convex ℝ K) (cl : Convex ℝ L) (ik : (interior K).Nonempty)
    (il : (interior L).Nonempty) :
    ∃ z : Space 2, let M := volume.real (K ∩ shift z L)
                  0 < M ∧ (∀ y, volume.real (K ∩ shift y L) ≤ M) ∧
                  M ^ (2 : ℝ)⁻¹ + (volume.real K * volume.real L / M) ^ (2 : ℝ)⁻¹ ≤
                    volume.real (K + L) ^ (2 : ℝ)⁻¹ :=
  dar_sets_of_bound Bodies.planar K L k l ck cl ik il

/-- The convex-body statement with no overlap or sum-volume certificate
in the hypotheses. The conclusion includes a maximizing translation. -/
theorem Geometry.dar_for_sets (G : Geometry) (h : G.GeometricInputs) {n : ℕ} (hn : 2 ≤ n)
    (K L : Set (Space n)) (k : IsCompact K) (l : IsCompact L)
    (ck : Convex ℝ K) (cl : Convex ℝ L) (ik : (interior K).Nonempty)
    (il : (interior L).Nonempty) :
    ∃ z : Space n, let M := volume.real (K ∩ shift z L)
                  0 < M ∧ (∀ y, volume.real (K ∩ shift y L) ≤ M) ∧
                  M ^ (n : ℝ)⁻¹ + (volume.real K * volume.real L / M) ^ (n : ℝ)⁻¹ ≤
                    volume.real (K + L) ^ (n : ℝ)⁻¹ :=
  dar_sets_of_bound (G.bound_from_inputs h hn) K L k l ck cl ik il

/-- For unit volumes Dar alone yields the FMP estimate. No
assumption on contact measures or the dimension induction is needed
for this implication. -/
theorem equal_volume_stability {n : ℕ} (hn : 0 < n) (P : Bodies n)
    (hK : volume P.K = 1) (hL : volume P.L = 1) (dar : P.Bound) :
    ∃ z : Space n, volume.real (P.K ∆ shift z P.L) ≤
      2 * Real.sqrt 2 * (n : ℝ) * Real.sqrt (radius volume n (P.K + P.L) / 2 - 1) := by
  let s := P.M ^ (n : ℝ)⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos P.posM _
  have hpow : s ^ n = P.M := Real.rpow_inv_natCast_pow P.posM.le hn.ne'
  have hx : volume.real P.K = 1 := by simp [Measure.real, hK]
  have hy : volume.real P.L = 1 := by simp [Measure.real, hL]
  have hs₁ : s ≤ 1 := by
    apply le_of_pow_le_pow_left₀ hn.ne' (by norm_num)
    rw [hpow, one_pow, ← hx]
    exact P.max_le.1
  obtain ⟨z, hz⟩ := (least_asymmetry P.compactK.measurableSet P.compactL.measurableSet
    hK hL P.maximum).1
  have hA : volume.real (P.K ∆ shift z P.L) = 2 * (1 - s ^ n) := by rw [hpow]; exact hz
  have hD : s + 1 / s ≤ radius volume n (P.K + P.L) := by
    unfold Bodies.Bound at dar
    rw [hx, hy, mul_one, Real.one_rpow] at dar
    exact dar
  have hid : 1 - 1 + 1 * radius volume n (P.K + P.L) ≤ radius volume n (P.K + P.L) := by simp
  refine ⟨z, ?_⟩
  have h := stability_fmp hn hs hs₁ hA (by norm_num : (0 : ℝ) < 1)
    (le_refl 1) (by simp : (1 : ℝ) = 1 ^ n / 1 ^ n) hD hid
  simpa only [one_add_one_eq_two, Real.one_rpow, mul_one] using h

namespace Geometry

variable (G : Geometry)

/-- The squared FMP inequality for dilates aK, bL of unit-volume sets.
Interpolation follows by applying the same bound to a second pair. -/
theorem fmp_of_geometric_inputs (h : G.GeometricInputs)
    {n : ℕ} (hn : 2 ≤ n) (P : Bodies n) (hK : volume P.K = 1) (hL : volume P.L = 1)
    {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    ∃ A : ℝ, IsLeast (range fun z => volume.real (P.K ∆ shift z P.L)) A ∧
      A ^ 2 ≤ 8 * (n : ℝ) ^ 2 * (radius volume n (a • P.K + b • P.L) / (a + b) - 1) *
        (a ^ n / b ^ n) ^ (n : ℝ)⁻¹ := by
  have bm := interpolate_of_dar (by omega : 0 < n) (G.bound_from_inputs h hn) P
  have hd := G.dar_of_geometric_inputs h hn P
  have hprod : volume.real P.K * volume.real P.L = 1 := by simp [Measure.real, hK, hL]
  rw [hprod, Real.div_rpow (by norm_num) P.posM.le, Real.one_rpow] at hd
  have hn₀ : 0 < n := by omega
  apply fmp_of_dar hn₀ P.compactK.measurableSet P.compactL.measurableSet P.convexK
    hK hL hb hab (Real.rpow_pos_of_pos P.posM ((n : ℝ)⁻¹)) _ hd bm
  rw [Real.rpow_inv_natCast_pow P.posM.le hn₀.ne']
  exact P.maximum

/-- Corollary 1.5 for unit volumes. The conclusion supplies a translate,
not just an estimate on a numerical deficit. -/
theorem weighted_of_geometric_inputs (h : G.GeometricInputs)
    {n : ℕ} (hn : 2 ≤ n) (P : Bodies n) (hK : volume P.K = 1) (hL : volume P.L = 1)
    {t ε : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (he : 0 ≤ ε)
    (hvol : volume.real ((1-t) • P.K + t • P.L) ≤ 1 + ε) :
    ∃ z : Space n, volume.real (P.K ∆ shift z P.L) ≤ 2 * Real.sqrt (n * ε / t) := by
  have hn₀ : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by positivity
  have bm := interpolate_of_dar (by omega : 0 < n) (G.bound_from_inputs h hn) P
  have hd := G.dar_of_geometric_inputs h hn P
  have hprod : volume.real P.K * volume.real P.L = 1 := by simp [Measure.real, hK, hL]
  rw [hprod, Real.div_rpow (by norm_num) P.posM.le, Real.one_rpow] at hd
  let s := P.M ^ (n : ℝ)⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos P.posM _
  have hpow : s ^ n = P.M := Real.rpow_inv_natCast_pow P.posM.le hn₀.ne'
  have hx : volume.real P.K = 1 := by simp [Measure.real, hK]
  have hs₁ : s ≤ 1 := by
    apply le_of_pow_le_pow_left₀ hn₀.ne' (by norm_num)
    rw [hpow, one_pow, ← hx]
    exact P.max_le.1
  let S := (1 - t) • P.K + t • P.L
  let d := radius volume n S
  have hi : 1 - 2 * min t (1 - t) + min t (1 - t) * radius volume n (P.K + P.L) ≤ d := by
    have ht₂ : t ≤ 1 - t := by linarith
    have hi := bm (1 - t - t) t (sub_nonneg.mpr ht₂) ht.le
    have hunit : radius volume n P.K = 1 := by simp [radius, hx]
    rw [hunit, mul_one, ← split_sum P.convexK ht.le ht₂] at hi
    rw [min_eq_left ht₂, show 1 - 2*t = 1 - t - t by ring]
    exact hi
  have hdp : d ^ n = volume.real S :=
    Real.rpow_inv_natCast_pow measureReal_nonneg hn₀.ne'
  have hdn : 0 ≤ d := Real.rpow_nonneg measureReal_nonneg _
  have hlin := one_add_mul_le_pow (show -2 ≤ d - 1 by linarith) n
  rw [show 1 + (d - 1) = d by ring, hdp] at hlin
  have hdε : (n : ℝ) * (d - 1) ≤ ε := by
    change volume.real S ≤ 1 + ε at hvol
    linarith
  obtain ⟨z, hz⟩ := (least_asymmetry P.compactK.measurableSet P.compactL.measurableSet
    hK hL P.maximum).1
  let A := volume.real (P.K ∆ shift z P.L)
  have hA : A = 2 * (1 - s ^ n) := by rw [hpow]; exact hz
  have hb := stability_weighted hn₀ hs hs₁ hA ht.le (by linarith) hd hi
  rw [min_eq_left (show t ≤ 1 - t by linarith), ← mul_div_assoc,
    div_le_iff₀ (by positivity)] at hb
  refine ⟨z, ?_⟩
  change A ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ ht]
  nlinarith only [hb, mul_le_mul_of_nonneg_left hdε hnR.le]

end Geometry

end Dar
