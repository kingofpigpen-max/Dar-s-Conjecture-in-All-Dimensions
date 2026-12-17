module

public import Dar.FormMirrorNormal

@[expose] public section

/-!
# Reflection preserves the metric pairing on a fitted boundary

An involutive isometry has squared determinant one. Applying
this to the conjugated reflection leaves the two weighted forms
and the volume density unchanged.
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Halfspace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {e : E} {k : ℕ}
  {M T A : E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem mirror_metric (hs : ∀ x y, ⟪M x,y⟫ = ⟪M y,x⟫)
    (hn : ∀ v, ⟪e,v⟫ = 0 → ⟪M (T e),T v⟫ = 0) (x y : E) :
    ⟪M (T (mirror e x)),T (mirror e y)⟫ = ⟪M (T x),T y⟫ := by
  have h (v w : E) : ⟪M (T (mirror e v - v)),T (mirror e w + w)⟫ = 0 := by
    obtain ⟨c,hc⟩ := mirror_difference e v
    rw [hc,add_sub_cancel_left,map_smul,map_smul,real_inner_smul_left,
      hn _ (by rw [inner_add_right,mirror_height,neg_add_cancel]),mul_zero]
  have h₁ := h x y
  have h₂ := h y x
  rw [hs] at h₂
  simp only [map_sub,map_add,inner_sub_left,inner_add_right,inner_sub_right,inner_add_left] at h₁ h₂
  linarith

theorem involution_weight {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
    (hi : A.comp A = .id ℝ E) (ha : A.IsInvertible)
    (hm : ∀ x y, ⟪M (A x),A y⟫ = ⟪M x,y⟫) (a d : Form E k) :
    weightedPair b M (a.compContinuousLinearMap A) (d.compContinuousLinearMap A) =
      weightedPair b M a d := by
  have h : (adjoint A).comp (M.comp A) = M := by
    ext x
    apply ext_inner_right ℝ
    intro y
    rw [comp_apply,comp_apply,adjoint_inner_left,hm]
  have hd : (components b A).det ^ 2 = 1 := by
    rw [sq,← Matrix.det_mul,← components_comp,hi,components_id,Matrix.det_one]
  have he := weightedPair_pullback b ha M a d
  rwa [h,hd,one_mul] at he

theorem pulled_mirror_weight {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ E)
    (hta : T.comp A = .id ℝ E) (hat : A.comp T = .id ℝ E)
    (hs : ∀ x y, ⟪M x,y⟫ = ⟪M y,x⟫)
    (hn : ∀ v, ⟪e,v⟫ = 0 → ⟪M (T e),T v⟫ = 0) (a d : Form E k) :
    weightedPair b M ((pullCLM (reflectionMap e) k a).compContinuousLinearMap A)
      ((pullCLM (reflectionMap e) k d).compContinuousLinearMap A) =
    weightedPair b M (a.compContinuousLinearMap A) (d.compContinuousLinearMap A) := by
  let R := reflectionMap e
  let L := T.comp (R.comp A)
  have hat' (x) : A (T x) = x := DFunLike.congr_fun hat x
  have hta' (x) : T (A x) = x := DFunLike.congr_fun hta x
  have h (x) : L (L x) = x := by
    change T (R (A (T (R (A x))))) = x
    rw [hat',show R (R (A x)) = A x from Submodule.reflection_reflection _ _,hta']
  have hm (x y : E) : ⟪M (L x),L y⟫ = ⟪M x,y⟫ := by
    change ⟪M (T (mirror e (A x))),T (mirror e (A y))⟫ = _
    rw [mirror_metric hs hn,hta',hta']
  have hi : L.IsInvertible :=
    ⟨{ toFun := L,invFun := L,left_inv := h,right_inv := h,map_add' := L.map_add,
        map_smul' := L.map_smul,continuous_toFun := L.continuous,continuous_invFun := L.continuous },rfl⟩
  have he (w : Form E k) :
      (pullCLM (reflectionMap e) k w).compContinuousLinearMap A =
        (w.compContinuousLinearMap A).compContinuousLinearMap L := by
    ext v
    change w (R ∘ A ∘ v) = w (A ∘ L ∘ v)
    congr 1
    funext i
    exact (hat' _).symm
  rw [he,he]
  exact involution_weight b (ContinuousLinearMap.ext h) hi hm _ _

end

end Dar.Forms.Halfspace
