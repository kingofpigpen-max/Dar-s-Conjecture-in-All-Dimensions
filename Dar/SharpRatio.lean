module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The second variation of the two-block examples

At the cube the first derivatives of both deficits vanish. The second
derivatives of the squared asymmetry, normalized volume and normalized
perimeter are 8(jk)², jkn/4 and jk, respectively. A one-sided comparison
of second derivatives avoids dividing by a vanishing deficit.
-/

open Set Filter Topology

namespace Dar

/-- The value and first two derivatives at one. -/
private def AtOne (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  f 1 = a ∧ ∃ d : ℝ → ℝ, (∀ᶠ x in 𝓝 1, HasDerivAt f (d x) x) ∧
    d 1 = b ∧ HasDerivAt d c 1

namespace AtOne

variable {f g : ℝ → ℝ} {a b c p q r : ℝ}

private theorem change_values (hf : AtOne f a b c) (ha : a = p) (hb : b = q) (hc : c = r) :
    AtOne f p q r := ha ▸ hb ▸ hc ▸ hf

private theorem constant (a : ℝ) : AtOne (fun _ => a) a 0 0 :=
  ⟨rfl, fun _ => 0, Eventually.of_forall (fun x => hasDerivAt_const x a), rfl,
    hasDerivAt_const 1 0⟩

private theorem add (hf : AtOne f a b c) (hg : AtOne g p q r) :
    AtOne (fun x => f x + g x) (a + p) (b + q) (c + r) := by
  obtain ⟨ha, d, hd, hb, hc⟩ := hf
  obtain ⟨hp, e, he, hq, hr⟩ := hg
  exact ⟨by simp only [ha, hp], fun x => d x + e x, (hd.and he).mono fun _ h => h.1.fun_add h.2,
    by simp only [hb, hq], hc.fun_add hr⟩

private theorem sub (hf : AtOne f a b c) (hg : AtOne g p q r) :
    AtOne (fun x => f x - g x) (a - p) (b - q) (c - r) := by
  obtain ⟨ha, d, hd, hb, hc⟩ := hf
  obtain ⟨hp, e, he, hq, hr⟩ := hg
  exact ⟨by simp only [ha, hp], fun x => d x - e x, (hd.and he).mono fun _ h => h.1.fun_sub h.2,
    by simp only [hb, hq], hc.fun_sub hr⟩

private theorem mul (hf : AtOne f a b c) (hg : AtOne g p q r) :
    AtOne (fun x => f x * g x) (a * p) (b * p + a * q) (c * p + 2 * b * q + a * r) := by
  obtain ⟨ha, d, hd, hb, hc⟩ := hf
  obtain ⟨hp, e, he, hq, hr⟩ := hg
  refine ⟨by simp only [ha, hp], fun x => d x * g x + f x * e x,
    (hd.and he).mono fun _ h => h.1.fun_mul h.2, by simp only [ha, hp, hb, hq], ?_⟩
  exact ((hc.fun_mul he.self_of_nhds).fun_add
    (hd.self_of_nhds.fun_mul hr)).congr_deriv (by simp only [ha, hp, hb, hq]; ring)

private theorem scale (hf : AtOne f a b c) (s : ℝ) :
    AtOne (fun x => s * f x) (s * a) (s * b) (s * c) := by
  obtain ⟨ha, d, hd, hb, hc⟩ := hf
  exact ⟨by simp only [ha], fun x => s * d x, hd.mono fun _ h => h.const_mul s,
    by simp only [hb], hc.const_mul s⟩

private theorem divide (hf : AtOne f a b c) (s : ℝ) :
    AtOne (fun x => f x / s) (a / s) (b / s) (c / s) := by
  obtain ⟨ha, d, hd, hb, hc⟩ := hf
  exact ⟨by simp only [ha], fun x => d x / s, hd.mono fun _ h => h.div_const s,
    by simp only [hb], hc.div_const s⟩

private theorem reciprocal (hf : AtOne f 1 b c) :
    AtOne (fun x => (f x)⁻¹) 1 (-b) (2 * b ^ 2 - c) := by
  obtain ⟨ha, d, hd, hb, hc⟩ := hf
  have he := hd.self_of_nhds
  have hn : f 1 ≠ 0 := ha.trans_ne one_ne_zero
  refine ⟨by simp [ha], fun x => -d x / (f x) ^ 2, ?_, by simp [ha, hb], ?_⟩
  · filter_upwards [hd, he.continuousAt.eventually_ne hn] with x h h'
    exact h.fun_inv h'
  · refine (hc.fun_neg.fun_div (he.fun_pow 2) (pow_ne_zero _ hn)).congr_deriv ?_
    simp [ha, hb]
    ring

private theorem power (hf : AtOne f 1 b c) (m : ℕ) :
    AtOne (fun x => f x ^ m) 1 (m * b) (m * c + m * ((m : ℝ) - 1) * b ^ 2) := by
  induction m with
  | zero => simpa using constant 1
  | succ m ih =>
    simp_rw [pow_succ]
    exact (ih.mul hf).change_values (by ring) (by push_cast; ring) (by push_cast; ring)

private theorem monomial (m : ℕ) :
    AtOne (fun x : ℝ => x ^ m) 1 m (m * ((m : ℝ) - 1)) := by
  have h : AtOne (fun x => x) 1 1 0 :=
    ⟨rfl, fun _ => 1, Eventually.of_forall hasDerivAt_id', rfl, hasDerivAt_const 1 1⟩
  exact (h.power m).change_values rfl (by ring) (by ring)

/-- At a right minimum with zero first derivative the second derivative
is nonnegative. Apply the mean value theorem on a short right interval. -/
private theorem second_nonneg (hf : AtOne f 0 0 c) (h : ∀ x, 1 ≤ x → 0 ≤ f x) :
    0 ≤ c := by
  obtain ⟨ha, d, hd, hb, hc⟩ := hf
  by_contra! hneg
  have he : ∀ᶠ x in 𝓝[>] (1 : ℝ), slope d 1 x < 0 :=
    (hc.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually (gt_mem_nhds hneg)
  obtain ⟨U, hU, hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hU hd)
  obtain ⟨x, hx, hxr⟩ := exists_between hlr.2
  have he' (y) (hy : y ∈ Icc 1 x) : y ∈ U ∧ HasDerivAt f (d y) y :=
    hsub ⟨hlr.1.trans_le hy.1, hy.2.trans_lt hxr⟩
  obtain ⟨y, hy, hdy⟩ := exists_hasDerivAt_eq_slope f d hx
    (fun y hy => (he' y hy).2.continuousAt.continuousWithinAt)
    (fun y hy => (he' y (Ioo_subset_Icc_self hy)).2)
  have hlt : slope d 1 y < 0 := hu ⟨(he' y (Ioo_subset_Icc_self hy)).1, hy.1⟩
  rw [slope_def_field, hb, sub_zero, hdy, ha, sub_zero] at hlt
  exact not_lt_of_ge (div_nonneg (div_nonneg (h x hx.le) (sub_nonneg.mpr hx.le))
    (sub_nonneg.mpr hy.1.le)) hlt

private theorem compare (hf : AtOne f 0 0 c) (hg : AtOne g 1 0 r)
    {C : ℝ} (h : ∀ x : ℝ, 1 ≤ x → f x ≤ C * (g x - 1)) : c ≤ C * r := by
  have hu := (((hg.sub (constant 1)).scale C).sub hf).change_values
    (p := 0) (q := 0) (r := C * r - c) (by ring) (by ring) (by ring)
  exact sub_nonneg.mp (hu.second_nonneg fun x hx => sub_nonneg.mpr (h x hx))

private theorem asymmetry (j k : ℕ) :
    AtOne (fun x : ℝ => (2 * (1 - (x ^ (j * k))⁻¹)) ^ 2) 0 0 (8 * ((j : ℝ) * k) ^ 2) := by
  have h := ((constant 1).sub (monomial (j * k)).reciprocal).scale 2
  simp_rw [sq]
  exact (h.mul h).change_values (by ring) (by ring) (by push_cast; ring)

end AtOne

/-- The lower bound on the volume stability constant forced by the
volume-preserving deformation with blocks of sizes j and k. -/
theorem sharp_volume_ratio {j k n : ℕ} (hj : 0 < j) (hk : 0 < k) (hn : n = j + k)
    {C : ℝ} (h : ∀ x : ℝ, 1 ≤ x → (2 * (1 - (x ^ (j * k))⁻¹)) ^ 2 ≤
      C * (((1 + x ^ k) / 2) ^ j * ((1 + (x ^ j)⁻¹) / 2) ^ k - 1)) :
    32 * (j : ℝ) * k ≤ C * n := by
  have u := ((AtOne.constant 1).add (AtOne.monomial k)).divide 2
  have v := ((AtOne.constant 1).add (AtOne.monomial j).reciprocal).divide 2
  have u' := u.change_values (p := 1) (by norm_num) rfl rfl
  have v' := v.change_values (p := 1) (by norm_num) rfl rfl
  have hv := ((u'.power j).mul (v'.power k)).change_values
    (p := 1) (q := 0) (r := (j : ℝ) * k * n / 4) (by ring) (by ring) (by rw [hn]; push_cast; ring)
  have he := (AtOne.asymmetry j k).compare hv h
  apply le_of_mul_le_mul_right _ (show 0 < (j : ℝ) * k by positivity)
  linarith only [he]

/-- The corresponding lower bound for anisotropic perimeter. -/
theorem sharp_perimeter_ratio {j k n : ℕ} (hj : 0 < j) (hk : 0 < k) (hn : n = j + k)
    {C : ℝ} (h : ∀ x : ℝ, 1 ≤ x → (2 * (1 - (x ^ (j * k))⁻¹)) ^ 2 ≤
      C * (((j : ℝ) * x ^ k + (k : ℝ) * (x ^ j)⁻¹) / (n : ℝ) - 1)) :
    8 * (j : ℝ) * k ≤ C := by
  have hn' : 0 < (n : ℝ) := by rw [hn]; positivity
  have hp := ((((AtOne.monomial k).scale j).add
    ((AtOne.monomial j).reciprocal.scale k)).divide n).change_values
      (p := 1) (q := 0) (r := (j : ℝ) * k) (by field_simp; rw [hn]; push_cast; ring)
      (by ring) (by field_simp; rw [hn]; push_cast; ring)
  have he := (AtOne.asymmetry j k).compare hp h
  apply le_of_mul_le_mul_right _ (show 0 < (j : ℝ) * k by positivity)
  linarith only [he]

end Dar
