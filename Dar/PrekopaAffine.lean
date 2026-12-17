module

public import Dar.PrekopaWedge

@[expose] public section

/-!
# Exterior powers of positive definite affine fields
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Dar.Prekopa

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {O : Set X} {R : X →ᴬ[ℝ] Operator V}

omit [FiniteDimensional ℝ V] in
private theorem affine_line (R : X →ᴬ[ℝ] Operator V) (x d : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => R (x+s • d)) (R.contLinear d) t := by
  have he (s : ℝ) : R (x+s • d) = R x + s • R.contLinear d := by
    rw [add_comm,add_comm (R x),← map_smul]
    exact R.map_vadd _ _
  simp_rw [he]
  exact line_deriv _ _ _

omit [FiniteDimensional ℝ V] in
private theorem affine_symm (ho : IsOpen O) {x : X} (hx : x ∈ O)
    (h : ∀ z ∈ O, (R z).IsPositive) (d : X) : (R.contLinear d).toLinearMap.IsSymmetric := by
  apply symmetric_deriv (affine_line R x d 0)
  have hh : Continuous (fun s : ℝ => x+s • d) := by fun_prop
  filter_upwards [hh.continuousAt.preimage_mem_nhds
    (ho.mem_nhds (show x+(0:ℝ) • d ∈ O by simpa using hx))] with s hs
  exact (h _ hs).isSymmetric

theorem affine_exterior (ho : IsOpen O) (hc : Convex ℝ O) (hk : IsCompact (closure O))
    (h : ∀ z ∈ O, (R z).IsPositive) (hp : ∀ z ∈ O, Definite (R z)) (k : ℕ) :
    ∃ D H, Interior O O (fun z => wedge k (R z)) D H := by
  let F := wedge (V := V) k
  have hF : ContDiff ℝ 2 F := wedge_smooth _
  have hF' : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hd := hF.differentiable (by norm_num)
  have hd' := hF'.differentiable (by norm_num)
  refine ⟨fun z d => fderiv ℝ F (R z) (R.contLinear d),
    fun z d e => fderiv ℝ (fderiv ℝ F) (R z) (R.contLinear d) (R.contLinear e),
    ho,hk,Subset.rfl,ho,hc,fun z _ => (hF.continuous.comp R.continuous).continuousAt,
    ?_,?_,?_,?_,fun z hz => wedge_nakano _ (h z hz) (hp z hz) _ (affine_symm ho hz h),
    fun _ hx hnx => False.elim (hnx hx)⟩
  · intro z _ d
    exact ((hF'.continuous.comp R.continuous).clm_apply continuous_const).continuousAt
  · intro z _ d e
    have hf := (hF'.continuous_fderiv (by norm_num)).comp R.continuous
    exact ((hf.clm_apply continuous_const).clm_apply continuous_const).continuousAt
  · intro x d t _
    exact (hd _).hasFDerivAt.comp_hasDerivAt t (affine_line R x d t)
  · intro x d e t _
    have ht := (hd' _).hasFDerivAt.comp_hasDerivAt t (affine_line R x d t)
    simpa using (ht.clm_apply (hasDerivAt_const t (R.contLinear e)))

end Dar.Prekopa
