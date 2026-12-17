module

public import Dar.FormNormalization

@[expose] public section

/-!
# Variation of the chart energy

In the affine chart the support functions vary as `H + t • F`.
The change of frame is fixed at the point of calculation and at
time zero. Its determinant therefore contributes the same factor
to the energy and to its derivative.
-/

open Module Filter ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n k : ℕ} {F H : V → ℝ} {x : V} {A : V →L[ℝ] V}

theorem tensor_line (hF : ContDiffAt ℝ 2 F x) (hH : ContDiffAt ℝ 2 H x) (t : ℝ) :
    tensor F (H + t • F) x = tensor F H x + t • tensor F F x := by
  have he : fderiv ℝ (H + t • F) =ᶠ[𝓝 x] fderiv ℝ H + t • fderiv ℝ F := by
    filter_upwards [hF.eventually (by simp),hH.eventually (by simp)] with y hf hh
    rw [fderiv_add (hh.differentiableAt (by simp)) ((hf.differentiableAt (by simp)).const_smul t),
      fderiv_const_smul (hf.differentiableAt (by simp))]
    rfl
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd' : DifferentiableAt ℝ (fderiv ℝ H) x :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  ext v
  apply ext_inner_right ℝ
  intro w
  rw [_root_.add_apply,_root_.smul_apply,inner_add_left,real_inner_smul_left,
    tensor_inner,tensor_inner,tensor_inner]
  simp only [metric,he.fderiv_eq,fderiv_add hd' (hd.const_smul t),
    fderiv_const_smul hd,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  ring

variable (b : OrthonormalBasis (Fin (n+1)) ℝ V)

/-- The volume density of the projective energy in the affine chart. -/
def chartWeight (F H : V → ℝ) (x : V) : ℝ :=
  (components b (tensor F H x)).det / density (n+1) F x

def chartEnergy (F H : V → ℝ) (α : Form V k) (x : V) : ℝ :=
  weightedPair b (tensor F H x) α α / density (n+1) F x

theorem chartWeight_pos (hx : 0 < F x)
    (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫) :
    0 < chartWeight b F H x :=
  div_pos (normalized_det_pos b hg) (inv_pos.mpr (pow_pos hx _))

theorem weightedPair_frame (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫)
    (φ ψ : Form V k) (L : V →L[ℝ] V) :
    weightedPair b L φ ψ =
      (components b (tensor F H x)).det * weightedPair b ((adjoint A).comp (L.comp A))
        (φ.compContinuousLinearMap A) (ψ.compContinuousLinearMap A) := by
  rw [weightedPair_pullback b (normalized_invertible hg),← mul_assoc,
    mul_comm _ (_ ^ 2),normalized_det b hg,one_mul]

theorem chartEnergy_frame (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫)
    (φ : Form V k) :
    chartEnergy b F H φ x = chartWeight b F H x * square (φ.compContinuousLinearMap A) := by
  rw [chartEnergy,weightedPair_frame b hg,normalized_iff.mp hg,weightedPair_id,
    chartWeight,square,div_mul_eq_mul_div]

theorem chartEnergy_variation (hF : ContDiffAt ℝ 2 F x) (hH : ContDiffAt ℝ 2 H x)
    (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫) (φ : Form V (k+1)) :
    HasDerivAt (fun t : ℝ => chartEnergy b F (H + t • F) φ x)
      (chartWeight b F H x * variation b (fun i => adjoint A (dualHessian F F x (A (b i))))
        (φ.compContinuousLinearMap A)) 0 := by
  let C := (adjoint A).comp ((tensor F F x).comp A)
  let M := fun t : ℝ => ContinuousLinearMap.id ℝ V + t • C
  have hM : HasDerivAt M C 0 := by
    simpa only [zero_add,one_smul] using!
      (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ V)).add
        ((hasDerivAt_id' (0 : ℝ)).smul_const C)
  have he (t : ℝ) : (adjoint A).comp ((tensor F (H + t • F) x).comp A) = M t := by
    rw [tensor_line hF hH]
    unfold M C
    rw [← normalized_iff.mp hg]
    ext v
    simp only [comp_apply,_root_.add_apply,_root_.smul_apply,map_add,map_smul]
  have h := (variation_derivative b hM (by simp [M]) (φ.compContinuousLinearMap A)).const_mul
    (chartWeight b F H x)
  refine h.congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro t
  dsimp only
  rw [chartEnergy,weightedPair_frame b hg,he,chartWeight,div_mul_eq_mul_div]

end

end Dar.Forms.Projective
