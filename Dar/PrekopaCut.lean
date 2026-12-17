module

public import Dar.PrekopaInterior

@[expose] public section

/-!
# A single affine cutoff
-/

open Set Filter Topology

namespace Dar.Prekopa

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Cut (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  f : X →L[ℝ] ℝ
  b : ℝ

namespace Cut

open Plateau

variable (q : Cut X)

noncomputable def height (x : X) := q.f x - q.b
noncomputable def factor (x : X) := value (q.height x)
noncomputable def first (x : X) := Plateau.slope (q.height x)
noncomputable def second (x : X) := accel (q.height x)

theorem height_cont : Continuous q.height := q.f.continuous.sub continuous_const
theorem factor_cont : Continuous q.factor := cont.comp q.height_cont
theorem first_cont : Continuous q.first := cont_slope.comp q.height_cont
theorem second_cont : Continuous q.second := cont_accel.comp q.height_cont

theorem halfSpace : Convex ℝ {x | 0 < q.height x} := by
  simp only [height,sub_pos]
  exact convex_halfSpace_gt q.f.toLinearMap.isLinear q.b

theorem nonneg (x : X) : 0 ≤ q.factor x := pow_nonneg (le_max_right _ _) _
theorem bound (x : X) : q.factor x ≤ 1 := le_one _
theorem eq_one {x : X} (hx : 1 ≤ q.height x) : q.factor x = 1 := one hx

private theorem height_deriv (x d : X) (s : ℝ) :
    HasDerivAt (fun t : ℝ => q.height (x+t • d)) (q.f d) s := by
  simp only [height,map_add,map_smul,smul_eq_mul]
  simpa using (((hasDerivAt_id' s).mul_const (q.f d)).const_add (q.f x)).sub_const q.b

theorem diff (x d : X) (s : ℝ) :
    HasDerivAt (fun t : ℝ => q.factor (x+t • d)) (q.first (x+s • d)*q.f d) s :=
  (value_deriv _).comp s (q.height_deriv x d s)

theorem diff2 (x d : X) (s : ℝ) :
    HasDerivAt (fun t : ℝ => q.first (x+t • d)) (q.second (x+s • d)*q.f d) s :=
  (slope_deriv _).comp s (q.height_deriv x d s)

theorem vanishes {x} (hx : q.height x ≤ 0) :
    q.factor x = 0 ∧ q.first x = 0 ∧ q.second x = 0 := zero hx

end Cut

theorem Interior.cut {O S : Set X} {g : X → Operator E} {D : X → First X E}
    {H : X → Second X E} (h : Interior O S g D H) (q : Cut X) :
    Interior O (S ∩ {x | 0 < q.height x}) (fun x => q.factor x • g x)
      (fun x => mulFirst (g x) (D x) q.f (q.factor x) (q.first x))
      (fun x => mulSecond (g x) (D x) (H x) q.f (q.factor x) (q.first x) (q.second x)) := by
  refine ⟨h.isOpen,h.compact,inter_subset_left.trans h.sub,
    h.openS.inter (isOpen_lt continuous_const q.height_cont),h.convex.inter q.halfSpace,
    fun x hx => q.factor_cont.continuousAt.smul (h.cont _ hx),?_,?_,?_,?_,?_,?_⟩
  · intro x hx d
    exact (q.factor_cont.continuousAt.smul (h.first _ hx d)).add
      ((q.first_cont.continuousAt.mul continuousAt_const).smul (h.cont _ hx))
  · intro x hx d e
    exact (((q.factor_cont.continuousAt.smul (h.second _ hx d e)).add
      ((q.first_cont.continuousAt.mul continuousAt_const).smul (h.first _ hx e))).add
      ((q.first_cont.continuousAt.mul continuousAt_const).smul (h.first _ hx d))).add
      (((q.second_cont.continuousAt.mul continuousAt_const).mul continuousAt_const).smul
        (h.cont _ hx))
  · intro x d s hs
    exact (q.diff x d s).smul (h.diff x d s hs)
  · intro x d e s hs
    have h₁ := (q.diff x d s).smul (h.diff2 x d e s hs)
    have h₂ := ((q.diff2 x d s).mul_const (q.f e)).smul (h.diff x d s hs)
    unfold mulFirst mulSecond
    rw [add_assoc (_ + _)]
    exact h₁.add h₂
  · intro x hx
    exact (h.nakano x hx.1).multiply q.f (Plateau.pos hx.2) (Plateau.log_concave _)
  · intro x hx hxs
    by_cases hs : x ∈ S
    · obtain ⟨ha,hb,hc⟩ := q.vanishes (le_of_not_gt (fun hp => hxs ⟨hs,hp⟩))
      unfold mulFirst mulSecond
      simp [ha,hb,hc]
      exact ⟨rfl,rfl⟩
    · obtain ⟨ha,hb,hc⟩ := h.zero x hx hs
      unfold mulFirst mulSecond
      simp [ha,hb,hc]
      exact ⟨rfl,rfl⟩

end Dar.Prekopa
