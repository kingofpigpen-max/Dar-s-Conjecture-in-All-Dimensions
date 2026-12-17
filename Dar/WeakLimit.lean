module

public import Dar.Competitor
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

/-!
# Smooth tests determine bounded weak limits in L²

The admissible tests form a linear subspace. Triviality of its
orthogonal complement follows from the fundamental lemma of the
calculus of variations. The uniform norm bound then gives the
claim for its closure.
-/

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

noncomputable section

namespace Testing

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def vanishing (F : ℝ → X) : Submodule ℝ X where
  carrier := {x | Tendsto (fun h => ⟪x,F h⟫) (𝓝[>] (0:ℝ)) (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [mem_ofPred_eq] at *
    simpa only [inner_add_left,zero_add] using hx.add hy
  smul_mem' := by
    intro r x hx
    simp only [mem_ofPred_eq] at *
    simpa only [real_inner_smul_left,mul_zero] using hx.const_mul r

theorem closure_vanish {F : ℝ → X} {C : ℝ} (hC : 0 < C) (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖F t‖ ≤ C)
    {x : X} (hx : x ∈ (vanishing F).topologicalClosure) :
    Tendsto (fun t => ⟪x,F t⟫) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  change x ∈ closure (vanishing F : Set X) at hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx (ε / 2 / C) (by positivity)
  change Tendsto (fun t => ⟪y,F t⟫) (𝓝[>] (0:ℝ)) (𝓝 0) at hy
  rw [dist_eq_norm,lt_div_iff₀ hC] at hd
  filter_upwards [h,Metric.tendsto_nhds.mp hy (ε / 2) (half_pos hε)] with t ht ht'
  rw [dist_zero_right] at ht' ⊢
  have hd' : ‖⟪x-y,F t⟫‖ < ε / 2 :=
    (norm_inner_le_norm (𝕜 := ℝ) _ _).trans_lt
      ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_lt hd)
  rw [show ⟪x,F t⟫ = ⟪x-y,F t⟫ + ⟪y,F t⟫ by rw [inner_sub_left,sub_add_cancel]]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hd' ht').trans_eq (add_halves ε))

variable {n : ℕ} {O : Set (E n)} {μ : Measure (E n)}

theorem dense_of_tests (ho : IsOpen O) [IsFiniteMeasure (volume.restrict O)]
    (S : Submodule ℝ (Lp ℝ 2 (volume.restrict O)))
    (hS : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ O →
      ∀ hφ : MemLp φ 2 (volume.restrict O), hφ.toLp φ ∈ S) :
    S.topologicalClosure = ⊤ := by
  apply S.topologicalClosure_eq_top_iff.mpr
  refine eq_bot_iff.mpr fun x hx => ?_
  have hx' : IntegrableOn (fun y => x y) O :=
    (Lp.memLp x).integrable (by norm_num)
  have hz : ∀ᵐ y ∂volume, y ∈ O → x y = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hx'.locallyIntegrableOn
    intro φ hφ hc hs
    have hp : MemLp φ 2 (volume.restrict O) := hφ.continuous.memLp_of_hasCompactSupport hc
    have h := (S.mem_orthogonal x).mp hx _ (hS φ hφ hs hp)
    rw [L2.inner_def] at h
    have hf (y : E n) (hy : y ∉ O) : φ y • x y = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)),zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf]
    refine (integral_congr_ae ?_).trans h
    filter_upwards [hp.coeFn_toLp] with y hy
    rw [Real.inner_apply,hy,smul_eq_mul]
  change x = 0
  apply Lp.ext
  have h : (fun y => x y) =ᵐ[volume.restrict O] (0 : E n → ℝ) :=
    (ae_restrict_iff' ho.measurableSet).mpr hz
  exact h.trans (Lp.coeFn_zero ℝ 2 (volume.restrict O)).symm

theorem lift_pair {x y : E n → ℝ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    ⟪hx.toLp x,hy.toLp y⟫ = ∫ p, x p * y p ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp,hy.coeFn_toLp] with p hx' hy'
  rw [Real.inner_apply,hx',hy']

end Testing

open Testing

theorem weak_limit {n : ℕ} {O : Set (E n)} (ho : IsOpen O) (hb : Bornology.IsBounded O)
    {f : ℝ → E n → ℝ}
    (hL : ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), IntegrableOn (fun y => (f h y)^2) O ∧
      (∫ y in O, (f h y)^2) ≤ C)
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), Measurable (f h))
    (ht : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ O →
      Tendsto (fun h => ∫ y in O, φ y * f h y) (𝓝[>] 0) (𝓝 0))
    {g : E n → ℝ} (hg : Measurable g) (hgb : ∃ M : ℝ, ∀ y ∈ O, ‖g y‖ ≤ M) :
    Tendsto (fun h => ∫ y in O, g y * f h y) (𝓝[>] 0) (𝓝 0) := by
  classical
  let μ : Measure (E n) := volume.restrict O
  let : IsFiniteMeasure μ := ⟨by rw [show μ = volume.restrict O from rfl,
    Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  let F (t : ℝ) : Lp ℝ 2 μ := if h : MemLp (f t) 2 μ then h.toLp (f t) else 0
  obtain ⟨C,hC⟩ := hL
  have hpair : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖F t‖ ≤ Real.sqrt (|C|+1) ∧
      ∀ (w : E n → ℝ) (hw : MemLp w 2 μ), ⟪hw.toLp w,F t⟫ = ∫ y in O, w y * f t y := by
    filter_upwards [hC,hm] with t hf ht'
    have hp : MemLp (f t) 2 μ :=
      (memLp_two_iff_integrable_sq ht'.aestronglyMeasurable).mpr hf.1
    rw [show F t = hp.toLp (f t) by simp [F,hp]]
    refine ⟨?_,fun _ hw => lift_pair hw hp⟩
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,lift_pair hp hp,Real.sq_sqrt (by positivity)]
    simpa only [pow_two] using hf.2.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hd : (vanishing F).topologicalClosure = ⊤ := by
    refine dense_of_tests ho _ (fun φ hφ hs hp => ?_)
    exact (ht φ hφ hs).congr' (hpair.mono fun t h => (h.2 φ hp).symm)
  obtain ⟨M,hM⟩ := hgb
  have hgp : MemLp g 2 μ := MemLp.of_bound hg.aestronglyMeasurable M
    ((ae_restrict_mem ho.measurableSet).mono hM)
  have hl := closure_vanish (x := hgp.toLp g) (C := Real.sqrt (|C|+1))
    (by positivity) (hpair.mono fun _ h => h.1) (by rw [hd]; exact Submodule.mem_top)
  exact hl.congr' (hpair.mono fun _ h => h.2 g hgp)

end

end Dar.Gibbs
