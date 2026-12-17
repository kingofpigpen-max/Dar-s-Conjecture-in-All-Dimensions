module

public import Dar.PrekopaJet

@[expose] public section

/-!
# A strict comparison path in simultaneous diagonal coordinates

Multiplication by exp(ε t(t−1)) leaves the endpoint values unchanged.
Along a moving test vector each diagonal entry contributes a square
to the excess in the second derivative.
-/

open Set Real
open scoped RealInnerProductSpace

namespace Dar.Prekopa

private theorem lin (t x y : ℝ) : Jet (fun s => x + s*y) t y 0 := by
  refine ⟨fun _ => y,Filter.Eventually.of_forall (fun s => ?_),rfl,hasDerivAt_const t y⟩
  simpa using ((hasDerivAt_id' s).mul_const y).const_add x

noncomputable def exponent (a b ε t : ℝ) :=
  log a + t*(log b-log a) + ε*(t*(t-1))

private theorem exponent_jet (a b ε t : ℝ) :
    ∃ d, Jet (exponent a b ε) t d (2*ε) := by
  have hi : Jet (fun s => s) t 1 0 := by simpa using lin t 0 1
  have hj : Jet (fun s => s-1) t 1 0 := by
    simpa [sub_eq_add_neg,add_comm] using lin t (-1) 1
  have hh := (lin t (log a) (log b-log a)).add ((hi.mul hj).const_mul ε)
  refine ⟨log b-log a + ε*(2*t-1),?_⟩
  unfold exponent
  convert hh using 1 <;>
  ring

private theorem entry_jet (a b ε t x y : ℝ) : ∃ d e,
    Jet (fun s => (x+(s-t)*y)^2 * exp (exponent a b ε s)) t d e ∧
      2*ε*(x^2 * exp (exponent a b ε t)) ≤ e + 2*(y^2 * exp (exponent a b ε t)) := by
  obtain ⟨d,hd⟩ := exponent_jet a b ε t
  have hj := Jet.affine t x y
  have h := (hj.mul hj).mul hd.exp
  simp only [sub_self,zero_mul,add_zero] at h
  refine ⟨_,_,by simpa only [sq] using h,?_⟩
  linarith only [mul_nonneg (sq_nonneg (2*y + d*x)) (exp_pos (exponent a b ε t)).le]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] (T : V →ₗ[ℝ] EuclideanSpace ℝ ι) (a b : ι → ℝ)

noncomputable def barrier (ε t : ℝ) (x : V) :=
  ∑ i, (T x i)^2 * exp (exponent (a i) (b i) ε t)

omit [FiniteDimensional ℝ V] in
theorem barrier_jet (ε t : ℝ) (x y : V) : ∃ d e,
    Jet (fun s => barrier T a b ε s (x + (s-t) • y)) t d e ∧
    2*ε * barrier T a b ε t x ≤ e + 2 * barrier T a b ε t y := by
  choose d e hd he using fun i => entry_jet (a i) (b i) ε t (T x i) (T y i)
  refine ⟨∑ i, d i,∑ i, e i,?_,?_⟩
  · simpa only [barrier,map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      using Jet.sum hd
  · rw [barrier,barrier,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => he i

theorem barrier_continuous :
    Continuous (fun z : ℝ × ℝ × V => barrier T a b z.1 z.2.1 z.2.2) := by
  have hT := T.continuous_of_finiteDimensional
  unfold barrier exponent
  fun_prop

omit [FiniteDimensional ℝ V] in
theorem barrier_pos (ε t : ℝ) {x : V} (hx : T x ≠ 0) :
    0 < barrier T a b ε t x := by
  have hn : ∃ i, T x i ≠ 0 := by
    by_contra! h
    exact hx (by ext i; exact h i)
  obtain ⟨i,hi⟩ := hn
  exact Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (exp_pos _).le)
    ⟨i,Finset.mem_univ i,mul_pos (sq_pos_of_ne_zero hi) (exp_pos _)⟩

omit [FiniteDimensional ℝ V] in
theorem barrier_scale (ε t c : ℝ) (x : V) :
    barrier T a b ε t (c • x) = c^2 * barrier T a b ε t x := by
  simp only [barrier,map_smul,PiLp.smul_apply,smul_eq_mul,mul_pow,mul_assoc,Finset.mul_sum]

omit [FiniteDimensional ℝ V] in
theorem barrier_left (ha : ∀ i, 0 < a i) (ε : ℝ) (x : V) :
    barrier T a b ε 0 x = ∑ i, (T x i)^2*a i := by
  simp [barrier,exponent,exp_log (ha _)]

omit [FiniteDimensional ℝ V] in
theorem barrier_right (hb : ∀ i, 0 < b i) (ε : ℝ) (x : V) :
    barrier T a b ε 1 x = ∑ i, (T x i)^2*b i := by
  simp [barrier,exponent,exp_log (hb _)]

omit [FiniteDimensional ℝ V] in
theorem barrier_zero (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (t : ℝ) (x : V) :
    barrier T a b 0 t x = ∑ i, (T x i)^2*(a i)^(1-t)*(b i)^t := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.rpow_def_of_pos (ha i),Real.rpow_def_of_pos (hb i),mul_assoc,← exp_add]
  unfold exponent
  congr 2
  ring

end Dar.Prekopa
