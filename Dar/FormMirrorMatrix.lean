module

public import Dar.FormMirrorCoefficient

@[expose] public section

/-!
# The reflected commutator for bilinear coefficients

The two forms can have different degrees. Only the reflection
identity of the principal coefficient on the boundary is needed.
The constant does not depend on the mollification radius.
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

variable {U : Set E} {v : E} {τ : ℝ} (B : E → Bilin E k l)

theorem matrix_bound (he : e ≠ 0) (hv : mirror e v = τ • v) (ht : τ * τ = 1)
    (hU : IsOpen U) (hi : P.K ⊆ U)
    (hd : ∀ a b, ∀ x ∈ U, ContDiffAt ℝ 1 (fun z => B z a b) x)
    (hb : ∀ x ∈ U, ⟪e,x⟫ = 0 → ∀ a b,
      τ * B x (pullCLM (reflectionMap e) k a) (pullCLM (reflectionMap e) l b) = B x a b) :
    ∃ M : ℝ, ∀ r (hr : 0 < r) (a : P.Data k) (b : P.Data l),
      |(∫ x in P.s, B x (fderiv ℝ (regular e P.measurable φ hr a) x v) (b x)) +
        (∫ x in P.s, B x (a x) (fderiv ℝ (regular e P.measurable φ hr b) x v))| ≤
        M * ‖a‖ * ‖b‖ := by
  let F := formFrame e k
  let G := formFrame e l
  have hp (i j) (x : E) (hx : x ∈ U) (h : ⟪e,x⟫ = 0) :
      F.sign i * G.sign j * τ * B x (F.ray i) (G.ray j) = B x (F.ray i) (G.ray j) := by
    have ht' := hb x hx h (F.ray i) (G.ray j)
    simp only [F.direction,G.direction,map_smul,LinearMap.smul_apply,smul_eq_mul] at ht'
    exact Eq.trans (by ring) ht'
  have hc (a b) : ContinuousOn (fun z => B z a b) P.K :=
    fun x hx => (hd a b x (hi hx)).continuousAt.continuousWithinAt
  choose M hM using fun i j => P.coordinate_bound_of_smooth F G φ he i j hv ht hU hi
    (hd (F.ray i) (G.ray j)) (hp i j)
  refine ⟨∑ i, ∑ j, M i j,fun r hr a b => ?_⟩
  have h : (∫ x in P.s, B x (a x) (fderiv ℝ (regular e P.measurable φ hr b) x v)) =
      ∑ i, ∑ j, ∫ x in P.s, P.term G F φ hr (fun z => (B z).flip) v b a j i x := by
    rw [Finset.sum_comm]
    exact P.integral_resolve G F φ hr (fun z => (B z).flip) v (fun c d => hc d c) b a
  rw [P.integral_resolve F G φ hr B v hc a b,h,← Finset.sum_add_distrib,
    Finset.sum_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_add_distrib,Finset.sum_mul,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hM i j r hr a b)

end

end Dar.Forms.Halfspace.Patch
