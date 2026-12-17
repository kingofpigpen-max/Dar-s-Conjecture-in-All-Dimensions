module

public import Dar.FormMirrorMatrix

@[expose] public section

/-!
# Exterior multiplication in a boundary-adapted basis

The parity of the symbol in one differentiating direction follows
from invariance of the bilinear metric under reflection. The
hypothesis on the direction holds for every member of a basis
containing the unit normal.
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

open ContinuousLinearMap

omit [BorelSpace E] [MeasurableSpace E] in
theorem mirror_exterior {v : E} {τ : ℝ} (hv : mirror e v = τ • v) (a : Form E k) :
    pullCLM (reflectionMap e) (k+1) (exterior v a) =
      τ • exterior v (pullCLM (reflectionMap e) k a) := by
  change (exterior v a).compContinuousLinearMap (reflectionMap e) = _
  rw [exterior_pullback]
  have h : adjoint (reflectionMap e) v = τ • v := by
    change adjoint (mirror e : E →L[ℝ] E) v = _
    rw [LinearIsometryEquiv.adjoint_eq_symm]
    exact hv
  let c := a.compContinuousLinearMap (reflectionMap e)
  let L : E →ₗ[ℝ] Form E (k+1) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).toLinearMap.comp
      (((ContinuousLinearMap.smulRightL ℝ E (Form E k)).flip c).toLinearMap.comp
        (innerSL ℝ (E := E)).toLinearMap)
  rw [h,exterior_uncurry,exterior_uncurry]
  exact L.map_smul τ v

omit [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
theorem basis_mirror {b : OrthonormalBasis ι ℝ E} {j : ι} (he : e = b j) (i : ι) :
    ∃ τ : ℝ, mirror e (b i) = τ • b i ∧ τ * τ = 1 := by
  classical
  subst e
  by_cases h : j = i
  · subst j
    refine ⟨-1,?_,by norm_num⟩
    rw [mirror,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
      real_inner_self_eq_norm_sq,b.norm_eq_one]
    norm_num
    module
  refine ⟨1,?_,one_mul _⟩
  rw [one_smul]
  exact fixed _ ((orthonormal_iff_ite.mp b.orthonormal j i).trans (ite_eq_right h))

variable {U : Set E} {v : E} {τ : ℝ} (B : E → Bilin E (k+1) (k+1))

theorem symbol_bound (he : e ≠ 0) (hv : mirror e v = τ • v) (ht : τ * τ = 1)
    (hU : IsOpen U) (hi : P.K ⊆ U)
    (hd : ∀ a b, ∀ x ∈ U, ContDiffAt ℝ 1 (fun z => B z a b) x)
    (hb : ∀ x ∈ U, ⟪e,x⟫ = 0 → ∀ a b,
      B x (pullCLM (reflectionMap e) (k+1) a) (pullCLM (reflectionMap e) (k+1) b) = B x a b) :
    ∃ M : ℝ, ∀ r (hr : 0 < r) (a : P.Data k) (b : P.Data (k+1)),
      |(∫ x in P.s, B x (exterior v (fderiv ℝ (regular e P.measurable φ hr a) x v)) (b x)) +
        (∫ x in P.s, B x (exterior v (a x)) (fderiv ℝ (regular e P.measurable φ hr b) x v))| ≤
        M * ‖a‖ * ‖b‖ := by
  refine P.matrix_bound φ (fun z => (B z).comp (exterior v)) he hv ht hU hi
    (fun a b => hd (exterior v a) b) ?_
  intro x hx h a b
  have h' := hb x hx h (exterior v a) b
  rw [mirror_exterior hv,map_smul,LinearMap.smul_apply,smul_eq_mul] at h'
  exact h'

end

end Dar.Forms.Halfspace.Patch
