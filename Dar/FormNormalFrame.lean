module

public import Dar.FormOrientedFlux
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

/-!
# Normal frame at a regular level

A reflection aligns one basis vector with the prescribed normal.
The quadratic form of the projective shape operator then controls the
normal component in that frame, even if it is only nonnegative on
tangent vectors.
-/

open Module ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology

namespace Dar.Forms

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {F H f : V → ℝ} {x : V} {N : V → V} {A : V →L[ℝ] V} {j : Fin (n+1)}

omit [FiniteDimensional ℝ V] in
theorem curry_pull (A : V →L[ℝ] V) (φ : Form V (k+1)) (v : V) :
    (φ.compContinuousLinearMap A).curryLeft v =
      (φ.curryLeft (A v)).compContinuousLinearMap A := by
  ext z
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

namespace Projective

theorem exists_normal_frame (hH : ContDiffAt ℝ 2 H x)
    (hp : ∀ v : V, v ≠ 0 → 0 < metric F H x v v) (hx : 0 < F x)
    {w : V} (hw : w ≠ 0) (j : Fin (n+1)) :
    ∃ (A : V →L[ℝ] V) (s : ℝ), 0 < s ∧
      (∀ v u, metric F H x (A v) (A u) = ⟪v,u⟫) ∧ A (b j) = s • F x • w := by
  obtain ⟨D,hD⟩ := exists_normalized hH hp
  have hd := normalized_invertible hD
  let v := D.inverse (F x • w)
  have hv : v ≠ 0 := by
    intro hz
    have h := congrArg D hz
    rw [show v = D.inverse (F x • w) from rfl,hd.self_apply_inverse,map_zero] at h
    exact smul_ne_zero hx.ne' hw h
  let u := ‖v‖⁻¹ • v
  have he : ‖b j‖ = ‖u‖ := by
    rw [b.norm_eq_one]
    exact (NormedSpace.norm_normalize_eq_one_iff.mpr hv).symm
  let R := (ℝ ∙ (b j - u))ᗮ.reflection
  refine ⟨D.comp R.toContinuousLinearEquiv.toContinuousLinearMap,‖v‖⁻¹,
    inv_pos.mpr (norm_pos_iff.mpr hv),?_,?_⟩
  · intro a c
    exact (hD (R a) (R c)).trans (R.inner_map_map a c)
  · change D (R (b j)) = _
    have hr : R (b j) = u := Submodule.reflection_sub he
    rw [hr,show u = ‖v‖⁻¹ • D.inverse (F x • w) from rfl,map_smul,hd.self_apply_inverse]

theorem tangent_shape (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫)
    {s : ℝ} (hs : 0 ≤ s) {L : V →L[ℝ] ℝ} (ht : ∀ i, i ≠ j → L (A (b i)) = 0)
    (hshape : ∀ v, L v = 0 → 0 ≤ metric F H x v (shape F N x 1 v))
    (c : Fin (n+1) → ℝ) (hc : c j = 0) :
    0 ≤ ∑ i, ∑ l, ⟪b l,A.inverse (shape F N x s (A (b i)))⟫ * c l * c i := by
  let v := ∑ i, c i • b i
  have htv : L (A v) = 0 := by
    simp only [v,map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : i = j
    · simp [h,hc]
    simp [ht i h]
  have he : shape F N x s = s • shape F N x 1 := by rw [shape,shape,one_smul]
  have hv : 0 ≤ ⟪v,A.inverse (shape F N x s (A v))⟫ := by
    rw [← hg v,(normalized_invertible hg).self_apply_inverse,he,_root_.smul_apply,
      ← tensor_inner,real_inner_smul_right,tensor_inner]
    exact mul_nonneg hs (hshape _ htv)
  simp only [v,map_sum,inner_sum,map_smul,real_inner_smul_right,
    sum_inner,real_inner_smul_left] at hv
  convert hv using 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

theorem chartFirst_tangent {α : V → Form V (k+1)}
    (ha : A.IsInvertible) (hf : ContDiffAt ℝ 1 f x) (hr : fderiv ℝ f x (N x) ≠ 0)
    (hα : DifferentiableAt ℝ α x) (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0)
    (hN : DifferentiableAt ℝ N x) {s : ℝ} (hn : A (b j) = s • F x • N x)
    (hzero : ∀ᶠ y in 𝓝 x, f y = f x → (α y).curryLeft (N y) = 0)
    {i : Fin (n+1)} (hi : fderiv ℝ f x (A (b i)) = 0) :
    (chartFirst b A F α x i).curryLeft (b j) =
      -((α x).compContinuousLinearMap A).curryLeft
        (A.inverse (shape F N x s (A (b i)))) := by
  obtain ⟨γ,hγ,hv,he⟩ := level_curve hf ⟨N x,hr⟩ hi
  have hγ' : Tendsto γ (𝓝 0) (𝓝 x) := by simpa only [hγ] using hv.continuousAt.tendsto
  have hz : ∀ᶠ t in 𝓝 0, (α (γ t)).curryLeft (N (γ t)) = 0 := by
    filter_upwards [he,hγ'.eventually hzero] with t ht h using h ht
  rw [chartFirst,curry_pull,hn,shape_contraction hγ hv hα hF hx hN s hz,
    curry_pull,ha.self_apply_inverse]
  rfl

end Projective

end

end Dar.Forms
