module

public import Dar.FormMirrorSymbol
public import Dar.FormMirrorOrder

@[expose] public section

/-!
# The paired principal parts of the differential and the trace

Exterior differentiation in the first integral and the principal
part of the formal adjoint in the second have a scale-independent
bound when paired in this order.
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

theorem matrix_integrable (M : E → Bilin E k l) (v : E)
    (hM : ∀ a b, ContinuousOn (fun x => M x a b) P.K)
    (a : P.Data k) (b : P.Data l) :
    IntegrableOn (fun x => M x (fderiv ℝ (regular e P.measurable φ hr a) x v) (b x)) P.s := by
  let F := formFrame e k
  let G := formFrame e l
  have he (x : E) : M x (fderiv ℝ (regular e P.measurable φ hr a) x v) (b x) =
      ∑ i, ∑ j, P.term F G φ hr M v a b i j x := resolve_apply F G _ _ _
  simp_rw [he]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    P.diff_integrable F G φ hr i j a b v (hM _ _)

variable {U : Set E} (B : E → Bilin E (k+1) (k+1)) (d : OrthonormalBasis ι ℝ E)

def dualPart (x : E) (a : Form E k) (T : E →L[ℝ] Form E (k+1)) : ℝ :=
  ∑ i, B x (exterior (d i) a) (T (d i))

theorem paired_bound {j : ι} (he : e = d j) (hU : IsOpen U) (hi : P.K ⊆ U)
    (hd : ∀ a b, ∀ x ∈ U, ContDiffAt ℝ 1 (fun z => B z a b) x)
    (hb : ∀ x ∈ U, ⟪e,x⟫ = 0 → ∀ a b,
      B x (pullCLM (reflectionMap e) (k+1) a) (pullCLM (reflectionMap e) (k+1) b) = B x a b) :
    ∃ M : ℝ, ∀ r (hr : 0 < r) (a : P.Data k) (b : P.Data (k+1)),
      |(∫ x in P.s, B x (extDeriv (regular e P.measurable φ hr a) x) (b x)) +
        (∫ x in P.s, dualPart B d x (a x) (fderiv ℝ (regular e P.measurable φ hr b) x))| ≤
        M * ‖a‖ * ‖b‖ := by
  have hn : e ≠ 0 := by rw [he]; exact d.orthonormal.ne_zero j
  have hc (a b) : ContinuousOn (fun z => B z a b) P.K :=
    fun x hx => (hd a b x (hi hx)).continuousAt.continuousWithinAt
  choose τ hτ ht using basis_mirror he
  choose M hM using fun i => P.symbol_bound φ B hn (hτ i) (ht i) hU hi hd hb
  refine ⟨∑ i, M i,fun r hr a b => ?_⟩
  let L (i : ι) (x : E) := (B x).comp (exterior (d i))
  have h₁ (i : ι) : IntegrableOn (fun x => B x
      (exterior (d i) (fderiv ℝ (regular e P.measurable φ hr a) x (d i))) (b x)) P.s :=
    P.matrix_integrable φ hr (L i) (d i) (fun c q => hc (exterior (d i) c) q) a b
  have h₂ (i : ι) : IntegrableOn (fun x => B x (exterior (d i) (a x))
      (fderiv ℝ (regular e P.measurable φ hr b) x (d i))) P.s :=
    P.matrix_integrable φ hr (fun x => (L i x).flip) (d i) (fun q c => hc (exterior (d i) c) q) b a
  have hx (x : E) : B x (extDeriv (regular e P.measurable φ hr a) x) (b x) =
      ∑ i, B x (exterior (d i) (fderiv ℝ (regular e P.measurable φ hr a) x (d i))) (b x) := by
    change B x (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ
      (fderiv ℝ (regular e P.measurable φ hr a) x)) _ = _
    rw [alternation d,map_sum,LinearMap.sum_apply]
  simp_rw [hx,dualPart]
  rw [integral_finsetSum _ (fun i _ => h₁ i),integral_finsetSum _ (fun i _ => h₂ i),
    ← Finset.sum_add_distrib,Finset.sum_mul,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hM i r hr a b)

end

end Dar.Forms.Halfspace.Patch
