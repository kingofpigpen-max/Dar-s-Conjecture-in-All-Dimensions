module

public import Dar.FormFrame
public import Dar.FormShape

@[expose] public section

/-!
# Differentiating the normal contraction

Tangency of the form holds along each boundary curve. A derivative
along that curve gives the boundary identity for the affine
connection. Its normal field can be rescaled before differentiation.
-/

open Module Filter
open scoped RealInnerProductSpace Topology

namespace Dar.Forms

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {k m : ℕ} {x v : V} {F H : V → ℝ} {α : V → Form V (k+1)} {N : V → V}

theorem action_insertion (ω : Form V (k+1)) (A : V →L[ℝ] V) (w : V) :
    (action (k+1) ω A).curryLeft w = ω.curryLeft (A w) + action k (ω.curryLeft w) A := by
  ext z
  change action (k+1) ω A (Fin.cons w z) =
    ω (Fin.cons (A w) z) + action k (ω.curryLeft w) A z
  rw [action_apply,action_apply,Fin.sum_univ_succ,Fin.cons_zero,Fin.update_cons_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.cons_succ,← Fin.cons_update]
  rfl

theorem contraction_derivative {γ : ℝ → V} (hγ : γ 0 = x) (hv : HasDerivAt γ v 0)
    (hα : DifferentiableAt ℝ α x) (hN : DifferentiableAt ℝ N x)
    (hzero : ∀ᶠ t in 𝓝 0, (α (γ t)).curryLeft (N (γ t)) = 0) :
    (fderiv ℝ α x v).curryLeft (N x) + (α x).curryLeft (fderiv ℝ N x v) = 0 := by
  subst x
  let C : Form V (k+1) →L[ℝ] V →L[ℝ] Form V k :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  have hc : HasFDerivAt C C (α (γ 0)) :=
    ContinuousLinearMap.hasFDerivAt (E := Form V (k+1)) (F := V →L[ℝ] Form V k) (𝕜 := ℝ) C
  have h₁ := (hc.comp (γ 0) hα.hasFDerivAt).clm_apply hN.hasFDerivAt
  have h : HasDerivAt (fun t => (α (γ t)).curryLeft (N (γ t)))
      ((fderiv ℝ α (γ 0) v).curryLeft (N (γ 0)) +
        (α (γ 0)).curryLeft (fderiv ℝ N (γ 0) v)) 0 := by
    rw [add_comm]
    exact h₁.comp_hasDerivAt 0 hv
  exact (h.congr_of_eventuallyEq (f₁ := fun _ => 0) (hzero.mono
    (fun _ ht => ht.symm))).unique (hasDerivAt_const 0 _)

theorem covariant_contraction (Γ : V → V → V →L[ℝ] V)
    {γ : ℝ → V} (hγ : γ 0 = x) (hv : HasDerivAt γ v 0)
    (hα : DifferentiableAt ℝ α x) (hN : DifferentiableAt ℝ N x)
    (hzero : ∀ᶠ t in 𝓝 0, (α (γ t)).curryLeft (N (γ t)) = 0) :
    (covariant Γ α v x).curryLeft (N x) =
      -(α x).curryLeft (fderiv ℝ N x v + Γ x v (N x)) := by
  have hz := hzero.self_of_nhds
  rw [hγ] at hz
  change (fderiv ℝ α x v).curryLeft (N x) -
    (action (k+1) (α x) (Γ x v)).curryLeft (N x) = _
  rw [action_insertion,hz,map_zero,_root_.zero_apply,add_zero,map_add,
    eq_neg_of_add_eq_zero_left (contraction_derivative hγ hv hα hN hzero)]
  abel

namespace Projective

theorem shape_contraction {γ : ℝ → V} (hγ : γ 0 = x) (hv : HasDerivAt γ v 0)
    (hα : DifferentiableAt ℝ α x) (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0)
    (hN : DifferentiableAt ℝ N x) (s : ℝ)
    (hzero : ∀ᶠ t in 𝓝 0, (α (γ t)).curryLeft (N (γ t)) = 0) :
    (covariant (gamma F) α v x).curryLeft (s • F x • N x) =
      -(α x).curryLeft (shape F N x s v) := by
  let U (y : V) := s • F y • N y
  have hu : DifferentiableAt ℝ U x := (hF.smul hN).const_smul s
  have he : ∀ᶠ t in 𝓝 0, (α (γ t)).curryLeft (U (γ t)) = 0 := by
    filter_upwards [hzero] with t ht
    simp [U,ht]
  have hd : fderiv ℝ U x v + gamma F x v (U x) = shape F N x s v := by
    rw [← (along hu v).deriv,gamma_apply]
    exact normal_derivative hF hx hN s v
  rw [← hd]
  exact covariant_contraction _ hγ hv hα hu he

variable [FiniteDimensional ℝ V]

/-- A boundary curve in every tangential frame direction suffices.
The factor q converts the flux into an oriented boundary density. -/
theorem frame_boundary (b : OrthonormalBasis (Fin m) ℝ V)
    (hF : ContDiffAt ℝ 2 F x) (hx : 0 < F x) (hH : ContDiffAt ℝ 3 H x)
    (hg : ∀ v w, metric F H x v w = ⟪v,w⟫) (hα : ContDiffAt ℝ 2 α x)
    (n : Fin m) (hN : DifferentiableAt ℝ N x)
    {s : ℝ} (hs : 0 ≤ s) (hn : b n = s • F x • N x)
    (hzero : (α x).curryLeft (N x) = 0)
    (ht : ∀ i, i ≠ n → ∃ γ : ℝ → V, γ 0 = x ∧ HasDerivAt γ (b i) 0 ∧
      ∀ᶠ t in 𝓝 0, (α (γ t)).curryLeft (N (γ t)) = 0)
    (h : F x * ‖fderiv ℝ N x‖ ≤ -fderiv ℝ F x (N x))
    {q : ℝ} (hq : 0 ≤ q) :
    (frame b hF hx.ne' hH hg hα).BoundaryValue
      (q * flux b (α x) (fun i => covariant (gamma F) α (b i) x) n) := by
  refine ⟨n,fun i => shape F N x s (b i),q,hq,rfl,?_,?_,
    fun c _ => shape_matrix_nonneg b hx.le hs h c⟩
  · change (α x).curryLeft (b n) = 0
    simp [hn,hzero]
  · intro i hi
    obtain ⟨γ,hγ,hv,hg'⟩ := ht i hi
    change (covariant (gamma F) α (b i) x).curryLeft (b n) =
      -(α x).curryLeft (shape F N x s (b i))
    rw [hn]
    exact shape_contraction hγ hv (hα.differentiableAt (by simp))
      (hF.differentiableAt (by simp)) hx.ne' hN s hg'

end Projective

end

end Dar.Forms
