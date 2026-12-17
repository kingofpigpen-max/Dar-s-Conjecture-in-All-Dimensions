module

public import Dar.FormLpMollify

@[expose] public section

/-!
# The output cutoff on local L² spaces
-/

open Module Filter Set MeasureTheory
open scoped Topology

namespace Dar.Forms.Halfspace.Cutoff

noncomputable section

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {e c : E} {U : Set E} (C : Cutoff e c U) {μ : Measure E}

omit [MeasurableSpace E] [BorelSpace E] in
theorem bound : ∃ b : ℝ, ∀ x, ‖C.θ x‖ ≤ b := by
  obtain ⟨b,hb⟩ := IsCompact.exists_bound_of_continuousOn C.compact
    C.smooth.continuous.continuousOn
  refine ⟨max b 0,fun x => ?_⟩
  by_cases hx : x ∈ tsupport C.θ
  · exact (hb x hx).trans (le_max_left _ _)
  rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
  exact le_max_right _ _

theorem memLp (f : Lp Y 2 μ) : MemLp (fun x => C.θ x • f x) 2 μ :=
  (Lp.memLp f).of_le_mul
    (C.smooth.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (C.bound.choose_spec x) (norm_nonneg _))

def multiply (f : Lp Y 2 μ) : Lp Y 2 μ := (C.memLp f).toLp _

theorem multiply_eq (f : Lp Y 2 μ) : C.multiply f =ᵐ[μ] fun x => C.θ x • f x :=
  MemLp.coeFn_toLp _

def multL (μ : Measure E) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Lp Y 2 μ →L[ℝ] Lp Y 2 μ :=
  LinearMap.mkContinuous
    { toFun := C.multiply
      map_add' := by
        intro f g
        apply Lp.ext
        refine (C.multiply_eq _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
        filter_upwards [Lp.coeFn_add f g,C.multiply_eq f,C.multiply_eq g] with x hx hf hg
        simp only [hx,Pi.add_apply,hf,hg,smul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        refine (C.multiply_eq _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
        filter_upwards [Lp.coeFn_smul c f,C.multiply_eq f] with x hx hf
        simp only [hx,Pi.smul_apply,hf,RingHom.id_apply,smul_comm c] }
    C.bound.choose (fun f => by
      change ‖C.multiply f‖ ≤ _
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [C.multiply_eq f] with x hx
      rw [hx,norm_smul]
      exact mul_le_mul_of_nonneg_right (C.bound.choose_spec x) (norm_nonneg _))

theorem multL_eq (f : Lp Y 2 μ) : C.multL μ Y f =ᵐ[μ] fun x => C.θ x • f x :=
  C.multiply_eq _

end

end Dar.Forms.Halfspace.Cutoff
