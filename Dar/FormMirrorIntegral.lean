module

public import Dar.FormMirrorPrincipal

@[expose] public section

/-!
# Expanding a local bilinear pairing in reflection coordinates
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

theorem coord_integrable (i : ι) (a : P.Data k) :
    IntegrableOn (fun x => F.coord i (a x)) P.s := by
  have h := ((P.coeff_mem F i a).locallyIntegrable (by norm_num)).integrableOn_isCompact P.compact
  refine (h.mono_set P.inside).congr_fun (fun x hx => ?_) P.measurable
  rw [coeff,P.doubled_eq a hx]

theorem diff_integrable (i : ι) (j : κ) (a : P.Data k) (b : P.Data l)
    (v : E) {f : E → ℝ} (hf : ContinuousOn f P.K) :
    IntegrableOn (fun x => F.coord i (fderiv ℝ (regular e P.measurable φ hr a) x v) *
      (f x * G.coord j (b x))) P.s := by
  have hd := (regular_smooth e P.measurable φ hr a).continuous_fderiv (by simp)
  have hc := (F.coord i).continuous.comp (hd.clm_apply (continuous_const (y := v)))
  exact IntegrableOn.continuousOn_mul_of_subset hc.continuousOn
    (IntegrableOn.continuousOn_mul_of_subset hf (P.coord_integrable G j b)
      P.compact P.measurable P.inside) P.compact P.measurable P.inside

abbrev Bilin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k l : ℕ) :=
  Form E k →ₗ[ℝ] Form E l →ₗ[ℝ] ℝ

variable (B : E → Bilin E k l) (v : E)

def term (a : P.Data k) (b : P.Data l) (i : ι) (j : κ) (x : E) : ℝ :=
  F.coord i (fderiv ℝ (regular e P.measurable φ hr a) x v) *
    (B x (F.ray i) (G.ray j) * G.coord j (b x))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem resolve_apply (L : Bilin E k l) (a : Form E k) (b : Form E l) :
    L a b = ∑ i, ∑ j, F.coord i a * (L (F.ray i) (G.ray j) * G.coord j b) := by
  conv_lhs => rw [← F.resolve a,← G.resolve b]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem integral_resolve (hB : ∀ a b, ContinuousOn (fun x => B x a b) P.K)
    (a : P.Data k) (b : P.Data l) :
    (∫ x in P.s, B x (fderiv ℝ (regular e P.measurable φ hr a) x v) (b x)) =
      ∑ i, ∑ j, ∫ x in P.s, P.term F G φ hr B v a b i j x := by
  have h (i : ι) (j : κ) : IntegrableOn (P.term F G φ hr B v a b i j) P.s :=
    P.diff_integrable F G φ hr i j a b v (hB _ _)
  have he (x : E) : B x (fderiv ℝ (regular e P.measurable φ hr a) x v) (b x) =
      ∑ i, ∑ j, P.term F G φ hr B v a b i j x :=
    resolve_apply F G _ _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h i j

end

end Dar.Forms.Halfspace.Patch
