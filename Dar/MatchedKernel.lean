module

public import Dar.TransverseContinuity

@[expose] public section

open Set Filter Topology Module

namespace Dar.Transverse

variable {V W ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {L : Filter ι}

/-!
# The common kernel after normalization

At matching points the horizontal rows of the three Hessians
annihilate the same subspace of codimension at most dim W. If
one row is onto, this subspace equals its kernel. Only the rows
need to converge, even if the other entries of the Hessians grow
without bound.
-/

variable {e : W →L[ℝ] V} {U P : V →L[ℝ] W}

noncomputable def normalizedRow (e : W →L[ℝ] V) (U : V →L[ℝ] W) :=
  (U.comp e).inverse.comp U

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem row_right (h : IsUnit (U.comp e)) (v : V) :
    U (e (normalizedRow e U v)) = U v := by
  change ((U.comp e) * (U.comp e).inverse) (U v) = U v
  rw [← ContinuousLinearMap.ringInverse_eq_inverse,Ring.mul_inverse_cancel _ h,one_apply_eq_self]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem row_left (h : IsUnit (U.comp e)) (w : W) :
    normalizedRow e U (e w) = w := by
  change ((U.comp e).inverse * (U.comp e)) w = w
  rw [← ContinuousLinearMap.ringInverse_eq_inverse,Ring.inverse_mul_cancel _ h,one_apply_eq_self]

omit [FiniteDimensional ℝ W] in
theorem row_kernel (h : IsUnit (U.comp e)) {N : Submodule ℝ V}
    (hd : finrank ℝ V ≤ finrank ℝ W + finrank ℝ N)
    (hu : ∀ v ∈ N, U v = 0) : N = LinearMap.ker U.toLinearMap := by
  have hs : Function.Surjective U := by
    intro w
    refine ⟨e ((U.comp e).inverse w),?_⟩
    change ((U.comp e) * (U.comp e).inverse) w = w
    rw [← ContinuousLinearMap.ringInverse_eq_inverse,Ring.mul_inverse_cancel _ h,one_apply_eq_self]
  have he := U.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at he
  have hl : N ≤ LinearMap.ker U.toLinearMap := fun x hx => hu x hx
  exact Submodule.eq_of_le_of_finrank_eq hl
    (le_antisymm (Submodule.finrank_mono hl) (by omega))

omit [FiniteDimensional ℝ W] in
theorem row_eq (h : IsUnit (U.comp e)) (h' : IsUnit (P.comp e)) {N : Submodule ℝ V}
    (hd : finrank ℝ V ≤ finrank ℝ W + finrank ℝ N)
    (hu : ∀ v ∈ N, U v = 0) (hp : ∀ v ∈ N, P v = 0) :
    normalizedRow e U = normalizedRow e P := by
  ext v
  have hz : v - e (normalizedRow e U v) ∈ N := by
    rw [row_kernel h hd hu,LinearMap.mem_ker]
    change U _ = 0
    rw [map_sub,row_right h,sub_self]
  have hh := hp _ hz
  rw [map_sub,sub_eq_zero] at hh
  exact (row_left h' _).symm.trans (congrArg (P.comp e).inverse hh.symm)


omit [FiniteDimensional ℝ V] in
theorem row_continuous (h : IsUnit (U.comp e)) : ContinuousAt (normalizedRow e) U := by
  have hi := (differentiableAt_inverse (𝕜 := ℝ) h).continuousAt
  rw [ContinuousLinearMap.ringInverse_eq_inverse] at hi
  have hc : ContinuousAt (fun P : V →L[ℝ] W => P.comp e) U := by fun_prop
  have ha : ContinuousAt (fun P : V →L[ℝ] W => (P.comp e).inverse) U :=
    hi.comp (f := fun P : V →L[ℝ] W => P.comp e) (x := U) hc
  unfold normalizedRow
  fun_prop

theorem row_limit [L.NeBot] (h : IsUnit (U.comp e)) (h' : IsUnit (P.comp e))
    {A B : ι → V →L[ℝ] W} (ha : Tendsto A L (𝓝 U)) (hb : Tendsto B L (𝓝 P))
    (hm : ∀ᶠ i in L, ∃ N : Submodule ℝ V, finrank ℝ V ≤ finrank ℝ W + finrank ℝ N ∧
      (∀ v ∈ N, A i v = 0) ∧ (∀ v ∈ N, B i v = 0)) :
    normalizedRow e U = normalizedRow e P := by
  have ho : IsOpen {Q : V →L[ℝ] W | IsUnit (Q.comp e)} :=
    Units.isOpen.preimage (show Continuous (fun Q : V →L[ℝ] W => Q.comp e) by fun_prop)
  have he : (normalizedRow e ∘ A) =ᶠ[L] (normalizedRow e ∘ B) := by
    filter_upwards [hm,ha (ho.mem_nhds h),hb (ho.mem_nhds h')] with i hi hi₁ hi₂
    obtain ⟨N,hd,hu,hp⟩ := hi
    exact row_eq hi₁ hi₂ hd hu hp
  exact tendsto_nhds_unique (((row_continuous h).tendsto.comp ha).congr' he)
    ((row_continuous h').tendsto.comp hb)

end Dar.Transverse
