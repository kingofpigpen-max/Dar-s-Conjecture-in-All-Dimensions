module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The induction on dimension for Dar's inequality

Fix the weight `a`. A witness in dimension `j` represents a pair of bodies,
including its relative position. The geometry is supplied through the
predicates in `DimData`. The abstract induction uses a planar inequality,
a first variation estimate and two geometric arguments about rank one.
The concrete planar theorem and the first variation are proved separately.

The proofs below establish the interval identity, comparison of the best
constants by products, the projection and facet estimates, and the deduction
of the multiplicative inequality in all dimensions from these inputs.
-/

namespace Dar

/-- The multiplier of the quotient on taking products with intervals of
lengths `a / (1 - a)` and `1`. -/
noncomputable def prismFactor (a : ℝ) : ℝ :=
  (a ^ a * (1 - a) ^ (1 - a)) * (1 + a / (1 - a)) / (a / (1 - a)) ^ a

theorem prismFactor_eq_one {a : ℝ} (ha : 1 / 2 < a) (hb : a < 1) :
    prismFactor a = 1 := by
  have ha₀ : 0 < a := by linarith
  have hr : 0 < 1 - a := sub_pos.mpr hb
  have hp := Real.rpow_pos_of_pos ha₀ a
  have hq := Real.rpow_pos_of_pos hr a
  unfold prismFactor
  rw [Real.div_rpow ha₀.le hr.le, Real.rpow_sub hr, Real.rpow_one]
  field_simp
  ring

/-- In the notation of the paper, `V = |K||L|` and `U = XY`. The dimension
of the projections or facets is `j`. The normalization is `M(K,L) = 1`. -/
theorem projection_facet_power {j : ℕ} {a c V U T s H N D E : ℝ}
    (hc : 0 < c) (hV : 0 < V) (hU : 0 ≤ U) (hT : 0 < T) (hs : 0 < s)
    (hD : 0 < D)
    (scalar : T / s * H ^ (2 * a - 1) ≤ c * (U / V) ^ a)
    (lower : D * U ^ a ≤ c ^ j * T * N ^ (2 * a - 1))
    (attained : E = c ^ (j + 1) * s / V ^ a) :
    H ^ (2 * a - 1) ≤ E / D * N ^ (2 * a - 1) := by
  have hVa := Real.rpow_pos_of_pos hV a
  rw [Real.div_rpow hU hV.le] at scalar
  refine le_of_mul_le_mul_left (scalar.trans ?_) (div_pos hT hs)
  calc
    c * (U ^ a / V ^ a) = c / (D * V ^ a) * (D * U ^ a) := by
      field_simp
    _ ≤ c / (D * V ^ a) * (c ^ j * T * N ^ (2 * a - 1)) :=
      mul_le_mul_of_nonneg_left lower (by positivity)
    _ = T / s * (E / D * N ^ (2 * a - 1)) := by
      rw [attained, pow_succ]
      field_simp

/-- Passing from the powered estimate to the factor ω in the paper. -/
theorem projection_facet_bound {a H N D E : ℝ} (ha : 1 / 2 < a)
    (hN : 0 < N) (hD : 0 < D) (hE : 0 < E)
    (hp : H ^ (2 * a - 1) ≤ E / D * N ^ (2 * a - 1)) :
    H ≤ (E / D) ^ (1 / (2 * a - 1)) * N := by
  have hd : 0 < 2 * a - 1 := by linarith
  have hq := div_pos hE hD
  have hw := Real.rpow_pos_of_pos hq (1 / (2 * a - 1))
  apply le_of_not_gt
  intro h
  have hlt := Real.rpow_lt_rpow (mul_pos hw hN).le h hd
  rw [Real.mul_rpow hw.le hN.le, ← Real.rpow_mul hq.le, one_div,
    inv_mul_cancel₀ hd.ne', Real.rpow_one] at hlt
  exact (not_lt_of_ge hp) hlt

/-- At a mixed cut, the maximal intersection improves on the given
intersection by a factor of at least ω⁻¹. -/
theorem mixed_cut_gain {H N ω : ℝ} (hH : 0 < H) (hω : 0 < ω) (hw : ω < 1)
    (bound : H ≤ ω * N) : H < ω⁻¹ * H ∧ ω⁻¹ * H ≤ N := by
  rw [inv_mul_eq_div]
  constructor
  · exact (lt_div_iff₀ hω).mpr (mul_lt_of_lt_one_right hH hw)
  · exact (div_le_iff₀ hω).mpr (by rwa [mul_comm N])

/-- The product of the two volumes, the volume of their Minkowski sum,
and their maximal intersection volume, all in the given dimension. -/
structure DarVolumes where
  prodVol : ℝ
  sumVol : ℝ
  maxVol : ℝ
  prod_pos : 0 < prodVol
  sum_pos : 0 < sumVol
  max_pos : 0 < maxVol

/-- The quotient whose infimum is the best constant `D j`. -/
noncomputable def DarVolumes.quotient (v : DarVolumes) (a : ℝ) (j : ℕ) : ℝ :=
  (a ^ a * (1 - a) ^ (1 - a)) ^ j * v.sumVol * v.maxVol ^ (2 * a - 1) /
    v.prodVol ^ a

/-- `slice j w p H` records a projection or a facet of an intersection
of area `H` in dimension `j`, with corresponding pair `p`. The predicate
`rankOne` means that either contact measure is concentrated on a line. -/
structure DimData (W : ℕ → Type*) where
  vol : ∀ j, W j → DarVolumes
  D : ℕ → ℝ
  maximumPosition : ∀ j, W j → Prop
  rankOne : ∀ j, W j → Prop
  slice : ∀ j, W (j + 1) → W j → ℝ → Prop

namespace DimData

variable {W : ℕ → Type*} (F : DimData W)

/-- The defining greatest-lower-bound property. No attainment is assumed. -/
structure Best (a : ℝ) : Prop where
  lower : ∀ j, 1 ≤ j → ∀ w : W j, F.D j ≤ (F.vol j w).quotient a j
  greatest : ∀ j, 1 ≤ j → ∀ d : ℝ,
    (∀ w : W j, d ≤ (F.vol j w).quotient a j) → d ≤ F.D j

/-- The two intervals and their products with arbitrary pairs. The
maximum intersection volume is unchanged because the shorter length is one. -/
structure Products (a : ℝ) : Prop where
  interval : ∃ w : W 1, (F.vol 1 w).prodVol = a / (1 - a) ∧
    (F.vol 1 w).sumVol = 1 + a / (1 - a) ∧ (F.vol 1 w).maxVol = 1
  prism : ∀ j, 1 ≤ j → ∀ w : W j, ∃ p : W (j + 1),
    (F.vol (j + 1) p).prodVol = (F.vol j w).prodVol * (a / (1 - a)) ∧
    (F.vol (j + 1) p).sumVol = (F.vol j w).sumVol * (1 + a / (1 - a)) ∧
    (F.vol (j + 1) p).maxVol = (F.vol j w).maxVol

/-- The planar inequality at a fixed weight. -/
def Plane (a : ℝ) : Prop :=
  ∀ w : W 2, 1 ≤ (F.vol 2 w).quotient a 2

/-- The minimizer is in maximum position and scaled to unit intersection. -/
structure Minimizer (a : ℝ) (j : ℕ) (w : W j) : Prop where
  position : F.maximumPosition j w
  normalized : (F.vol j w).maxVol = 1
  attained : F.D j = (F.vol j w).quotient a j

/-- The first variation and weighted arithmetic-geometric mean estimate
for projections and facets. It does not involve the lower-dimensional constant. -/
def Scalar (a : ℝ) : Prop :=
  ∀ j, 2 ≤ j → F.D (j + 1) < 1 →
    ∀ w : W (j + 1), F.Minimizer a (j + 1) w →
    ∀ (p : W j) (H : ℝ), F.slice j w p H →
      (F.vol j p).sumVol / (F.vol (j + 1) w).sumVol * H ^ (2 * a - 1) ≤
      (a ^ a * (1 - a) ^ (1 - a)) *
        ((F.vol j p).prodVol / (F.vol (j + 1) w).prodVol) ^ a

/-- A single factor works for every normalized minimizing pair, including
the rescaled pairs obtained after making balanced cuts. -/
def SliceBound (a : ℝ) (j : ℕ) (ω : ℝ) : Prop :=
  ∀ w : W (j + 1), F.Minimizer a (j + 1) w →
    ∀ (p : W j) (H : ℝ), F.slice j w p H → H ≤ ω * (F.vol j p).maxVol

/-- Geometric input from the mixed-cut and prism arguments in §4. -/
def Exclusion (a : ℝ) : Prop :=
  ∀ j, 2 ≤ j → F.D (j + 1) < 1 →
    ∀ ω : ℝ, 0 < ω → ω < 1 → F.SliceBound a j ω →
    ∀ w : W (j + 1), F.Minimizer a (j + 1) w → ¬ F.rankOne (j + 1) w

/-- Geometric input from §§5–7, independent of the constant in dimension `j`. -/
def RankOneExists (a : ℝ) : Prop :=
  ∀ j, 2 ≤ j → F.D (j + 1) < 1 →
    ∃ w : W (j + 1), F.Minimizer a (j + 1) w ∧ F.rankOne (j + 1) w

variable {a : ℝ}

private theorem weight_pos (ha : 1 / 2 < a) (hb : a < 1) :
    0 < a ^ a * (1 - a) ^ (1 - a) :=
  mul_pos (Real.rpow_pos_of_pos (by linarith : 0 < a) _)
    (Real.rpow_pos_of_pos (sub_pos.mpr hb) _)

theorem product_step (ha : 1 / 2 < a) (hb : a < 1)
    (best : F.Best a) (products : F.Products a) {j : ℕ} (hj : 1 ≤ j) :
    F.D (j + 1) ≤ F.D j := by
  apply best.greatest j hj
  intro w
  obtain ⟨p, hV, hs, hm⟩ := products.prism j hj w
  have ht : 0 < a / (1 - a) := div_pos (by linarith) (sub_pos.mpr hb)
  refine (best.lower (j + 1) (Nat.le.step hj) p).trans_eq ?_
  calc
    (F.vol (j + 1) p).quotient a (j + 1) =
        (F.vol j w).quotient a j * prismFactor a := by
      unfold DarVolumes.quotient prismFactor
      rw [hV, hs, hm, Real.mul_rpow (F.vol j w).prod_pos.le ht.le, pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (F.vol j w).quotient a j := by rw [prismFactor_eq_one ha hb, mul_one]

theorem best_le_one (ha : 1 / 2 < a) (hb : a < 1)
    (best : F.Best a) (products : F.Products a) {j : ℕ} (hj : 1 ≤ j) :
    F.D j ≤ 1 := by
  induction j, hj using Nat.le_induction with
  | base =>
    obtain ⟨w, hV, hs, hm⟩ := products.interval
    refine (best.lower 1 le_rfl w).trans_eq ?_
    unfold DarVolumes.quotient
    rw [hV, hs, hm, pow_one, Real.one_rpow, mul_one]
    exact prismFactor_eq_one ha hb
  | succ j hj ih => exact (F.product_step ha hb best products hj).trans ih

theorem slice_bound_of_drop (ha : 1 / 2 < a) (hb : a < 1)
    (best : F.Best a) (scalar : F.Scalar a) {j : ℕ} (hj : 2 ≤ j)
    (hsub : F.D (j + 1) < 1) (hdrop : F.D (j + 1) < F.D j) :
    F.SliceBound a j ((F.D (j + 1) / F.D j) ^ (1 / (2 * a - 1))) := by
  intro w hw p H hp
  have hc := weight_pos ha hb
  have hatt := hw.attained
  unfold DarVolumes.quotient at hatt
  rw [hw.normalized, Real.one_rpow, mul_one] at hatt
  have hE : 0 < F.D (j + 1) := by
    rw [hatt]
    exact div_pos (mul_pos (pow_pos hc _) (F.vol (j + 1) w).sum_pos)
      (Real.rpow_pos_of_pos (F.vol (j + 1) w).prod_pos a)
  have hD := hE.trans hdrop
  have hlow := best.lower j (Nat.le_trans (by decide : 1 ≤ 2) hj) p
  unfold DarVolumes.quotient at hlow
  have lower := (le_div_iff₀ (Real.rpow_pos_of_pos (F.vol j p).prod_pos a)).mp hlow
  apply projection_facet_bound ha (F.vol j p).max_pos hD hE
  exact projection_facet_power hc (F.vol (j + 1) w).prod_pos (F.vol j p).prod_pos.le
    (F.vol j p).sum_pos (F.vol (j + 1) w).sum_pos hD (scalar j hj hsub w hw p H hp)
    lower hatt

/-- The dimension step does not invoke the planar inequality. -/
theorem dimension_step (ha : 1 / 2 < a) (hb : a < 1)
    (best : F.Best a) (products : F.Products a) (scalar : F.Scalar a)
    (exclude : F.Exclusion a) (rankOne : F.RankOneExists a) {j : ℕ} (hj : 2 ≤ j) :
    F.D (j + 1) = F.D j := by
  have hj₁ := Nat.le_trans (by decide : 1 ≤ 2) hj
  refine le_antisymm (F.product_step ha hb best products hj₁) (le_of_not_gt ?_)
  intro hdrop
  have hsub := hdrop.trans_le (F.best_le_one ha hb best products hj₁)
  obtain ⟨w, hw, hline⟩ := rankOne j hj hsub
  have hE : 0 < F.D (j + 1) := by
    rw [hw.attained]
    exact div_pos (mul_pos (mul_pos (pow_pos (weight_pos ha hb) _)
      (F.vol (j + 1) w).sum_pos) (Real.rpow_pos_of_pos (F.vol (j + 1) w).max_pos _))
      (Real.rpow_pos_of_pos (F.vol (j + 1) w).prod_pos _)
  have hD := hE.trans hdrop
  have hq := div_pos hE hD
  have hd : 0 < 2 * a - 1 := by linarith
  have hω := Real.rpow_pos_of_pos hq (1 / (2 * a - 1))
  have hw₁ := Real.rpow_lt_one hq.le ((div_lt_one hD).mpr hdrop) (one_div_pos.mpr hd)
  exact exclude j hj hsub _ hω hw₁ (F.slice_bound_of_drop ha hb best scalar hj hsub hdrop)
    w hw hline

/-- The explicit base is the plane, with the reverse bound from intervals. -/
theorem best_eq_plane (ha : 1 / 2 < a) (hb : a < 1)
    (best : F.Best a) (products : F.Products a) (plane : F.Plane a)
    (scalar : F.Scalar a) (exclude : F.Exclusion a) (rankOne : F.RankOneExists a)
    {n : ℕ} (hn : 2 ≤ n) : F.D n = F.D 2 ∧ F.D 2 = 1 := by
  constructor
  · induction n, hn using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (F.dimension_step ha hb best products scalar exclude rankOne hj).trans ih
  · exact le_antisymm (F.best_le_one ha hb best products (by decide : 1 ≤ 2))
      (best.greatest 2 (by decide) 1 plane)

/-- Multiplicative Dar inequality at the fixed weight, conditional on the
stated geometric inputs. -/
theorem product_inequality (ha : 1 / 2 < a) (hb : a < 1)
    (best : F.Best a) (products : F.Products a) (plane : F.Plane a)
    (scalar : F.Scalar a) (exclude : F.Exclusion a) (rankOne : F.RankOneExists a)
    {n : ℕ} (hn : 2 ≤ n) (w : W n) :
    (F.vol n w).prodVol ^ a ≤ (a ^ a * (1 - a) ^ (1 - a)) ^ n *
      (F.vol n w).sumVol * (F.vol n w).maxVol ^ (2 * a - 1) := by
  obtain ⟨hn₂, h₂⟩ := F.best_eq_plane ha hb best products plane scalar exclude rankOne hn
  have h := best.lower n (Nat.le_trans (by decide : 1 ≤ 2) hn) w
  rw [hn₂, h₂, DarVolumes.quotient, le_div_iff₀ (Real.rpow_pos_of_pos (F.vol n w).prod_pos a),
    one_mul] at h
  exact h

end DimData

end Dar
