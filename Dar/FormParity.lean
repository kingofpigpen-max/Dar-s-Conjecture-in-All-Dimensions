module

public import Dar.FormFlatChart
public import Dar.FormCoordinates

@[expose] public section

/-!
# Reflection of alternating forms

The pullback by reflection acts trivially on the component with one
normal slot already contracted. Thus a reflection-invariant form and
its exterior derivative both satisfy the absolute condition on the
hyperplane. No coordinates or choice of basis enter this argument.
-/

open Module Set Filter Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace Dar.Forms.Halfspace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e x : E} {k : ℕ}

abbrev reflectionMap (e : E) : E →L[ℝ] E :=
  (mirror e).toContinuousLinearEquiv.toContinuousLinearMap

theorem mirror_difference (e v : E) : ∃ c : ℝ, mirror e v = v + c • e := by
  refine ⟨-(2 * (⟪e,v⟫ / ‖e‖^2)),?_⟩
  rw [mirror,reflection_orthogonal_apply,reflection_singleton_apply,neg_smul,mul_smul]
  simp only [RCLike.ofReal_real_eq_id,id_eq,two_smul]
  abel

theorem contraction_reflection (α : Form E (k+1)) (e : E) :
    (α.curryLeft e).compContinuousLinearMap (reflectionMap e) = α.curryLeft e := by
  apply ContinuousAlternatingMap.ext
  intro z
  let a := (α.curryLeft e).toAlternatingMap
  have hz (w : Fin k → E) (i : Fin k) : a (Function.update w i e) = 0 := by
    change α (Matrix.vecCons e (Function.update w i e)) = 0
    apply α.map_eq_zero_of_eq _ _ (Fin.succ_ne_zero i)
    simp
  let f (s : Finset (Fin k)) (i : Fin k) := if i ∈ s then mirror e (z i) else z i
  have he (s : Finset (Fin k)) : a (f s) = a z := by
    induction s using Finset.induction_on with
    | empty => simp [f]
    | @insert i s hi ih =>
      have hw : f (insert i s) = Function.update (f s) i (mirror e (z i)) := by
        funext j
        by_cases h : j = i
        · subst j; simp [f]
        · simp [f,h]
      have hr : Function.update (f s) i (z i) = f s := by
        simpa only [show f s i = z i by simp [f,hi]] using Function.update_eq_self i (f s)
      obtain ⟨c,hc⟩ := mirror_difference e (z i)
      rw [hw,hc,a.map_update_add,a.map_update_smul,hz,smul_zero,add_zero,hr,ih]
  have hu : f Finset.univ = reflectionMap e ∘ z := by
    funext i
    simp only [f,Finset.mem_univ,ite_true]
    rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,← hu]
  exact he _

theorem reflection_absolute (α : Form E (k+1))
    (hα : α.compContinuousLinearMap (reflectionMap e) = α) : α.curryLeft e = 0 := by
  have h := congrArg (fun z : Form E (k+1) => z.curryLeft e) hα
  have he : reflectionMap e e = -e := reflection_orthogonalComplement_singleton_eq_neg e
  simp only [ContinuousAlternatingMap.curryLeft_compContinuousLinearMap,he,map_neg] at h
  have hn : -(α.curryLeft e) = α.curryLeft e := by
    have hs : (-(α.curryLeft e)).compContinuousLinearMap (reflectionMap e) =
        -((α.curryLeft e).compContinuousLinearMap (reflectionMap e)) := by ext; rfl
    rw [hs,contraction_reflection] at h
    exact h
  ext v
  exact eq_zero_of_neg_eq (DFunLike.congr_fun hn v)

def averageForm (e : E) (α : E → Form E k) : E → Form E k :=
  (2 : ℝ)⁻¹ • (α + pull (reflectionMap e) α)

theorem average_invariant (e : E) (α : E → Form E k) :
    pull (reflectionMap e) (averageForm e α) = averageForm e α := by
  let R := reflectionMap e
  have hr (x : E) : R (R x) = x := reflection_reflection _ _
  have ht (v : Fin k → E) : R ∘ R ∘ v = v := funext fun i => hr (v i)
  ext x v
  change ((2 : ℝ)⁻¹ • (α (R x) + (α (R (R x))).compContinuousLinearMap R) :
    Form E k) (R ∘ v) = ((2 : ℝ)⁻¹ • (α x + (α (R x)).compContinuousLinearMap R) :
    Form E k) v
  simp only [hr,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,ht,add_comm]

theorem average_smooth {α : E → Form E k} (hα : ContDiff ℝ ∞ α) :
    ContDiff ℝ ∞ (averageForm e α) :=
  contDiff_const.smul (hα.add (contDiff_iff_contDiffAt.mpr fun _ =>
    pull_contDiff _ hα.contDiffAt))

theorem invariant_boundary {α : E → Form E (k+1)} (hα : pull (reflectionMap e) α = α)
    (hx : ⟪e,x⟫ = 0) : (α x).curryLeft e = 0 := by
  have h := congrFun hα x
  rw [pull,show reflectionMap e x = x from fixed e hx] at h
  exact reflection_absolute _ h

theorem invariant_derivative {α : E → Form E k} (hα : pull (reflectionMap e) α = α)
    (hd : DifferentiableAt ℝ α x) (hx : ⟪e,x⟫ = 0) : (extDeriv α x).curryLeft e = 0 := by
  have h : reflectionMap e x = x := fixed e hx
  have hd' : DifferentiableAt ℝ α (reflectionMap e x) := by rwa [h]
  have he := extDeriv_pull (reflectionMap e) hd'
  rw [hα,h] at he
  exact reflection_absolute _ he.symm

end

end Dar.Forms.Halfspace
