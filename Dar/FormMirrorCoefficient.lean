module

public import Dar.FormMirrorIntegral

@[expose] public section

/-!
# Local coefficients

A smooth scalar coefficient which has its assigned parity on
the boundary admits a Lipschitz extension on the positive side
with the same boundary identity. The extension agrees with the
coefficient throughout the compact patch.
-/

open Module Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace NNReal ContDiff

namespace Dar.Forms.Halfspace.Patch

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {e : E} (P : Patch e) {k l : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  (F : Frame (pullCLM (reflectionMap e) k) ι)
  (G : Frame (pullCLM (reflectionMap e) l) κ)
  (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : 0 < r)

variable {U : Set E} {v : E} {τ : ℝ} {f : E → ℝ}

omit [BorelSpace E] in
theorem coefficient_extension (hU : IsOpen U) (hi : P.K ⊆ U)
    (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x) {σ : ℝ}
    (hb : ∀ x ∈ U, ⟪e,x⟫ = 0 → σ * f x = f x) :
    ∃ (g : E → ℝ) (C : ℝ≥0), LipschitzWith C g ∧ EqOn f g P.K ∧
      ∀ x, ⟪e,x⟫ = 0 → σ * g x = g x := by
  obtain ⟨K,hK,h₁,h₂⟩ := exists_compact_between P.compact hU hi
  obtain ⟨b,hd,_,hs,hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_interior P.compact.isClosed h₁
  have hn {x : E} (h : x ∉ K) : b x = 0 := by
    by_contra h'
    exact h (interior_subset (hs ▸ (show x ∈ Function.support b from h')))
  have hcomp : HasCompactSupport (fun x => b x * f x) := by
    refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hK.isClosed)
    intro x hx
    by_contra h
    exact hx (by simp only [hn h,zero_mul])
  have hc : ContDiff ℝ 1 (fun x => b x * f x) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ K
    · exact hd.contDiffAt.mul (hf x (h₂ hx))
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [hn hy,zero_mul])
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcomp hc one_ne_zero
  refine ⟨_,C,hC,fun x hx => by simp only [(hone x).mp hx,one_mul],fun x hx => ?_⟩
  by_cases hm : x ∈ K
  · rw [mul_left_comm,hb x (h₂ hm) hx]
  rw [hn hm,zero_mul,mul_zero]

theorem coordinate_bound_of_smooth (he : e ≠ 0) (i : ι) (j : κ)
    (hv : mirror e v = τ • v) (ht : τ * τ = 1)
    (hU : IsOpen U) (hi : P.K ⊆ U)
    (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x)
    (hb : ∀ x ∈ U, ⟪e,x⟫ = 0 → F.sign i * G.sign j * τ * f x = f x) :
    ∃ M : ℝ, ∀ r (hr : 0 < r) (a : P.Data k) (b : P.Data l),
      |(∫ x in P.s, F.coord i (fderiv ℝ (regular e P.measurable φ hr a) x v) *
        (f x * G.coord j (b x))) +
        (∫ x in P.s, G.coord j (fderiv ℝ (regular e P.measurable φ hr b) x v) *
        (f x * F.coord i (a x)))| ≤ M * ‖a‖ * ‖b‖ := by
  obtain ⟨g,C,hg,h,hb'⟩ := P.coefficient_extension hU hi hf hb
  obtain ⟨M,hM⟩ := P.coordinate_bound F G φ he i j hv ht hg.lipschitzOnWith hb'
  refine ⟨M,fun r hr a b => le_trans (le_of_eq ?_) (hM r hr a b)⟩
  apply congrArg abs
  apply congrArg₂ (· + ·) <;> apply setIntegral_congr_fun P.measurable <;>
    intro x hx <;> simp only [h (P.inside hx)]

end

end Dar.Forms.Halfspace.Patch
