module

public import Dar.EllipsoidApprox

@[expose] public section

/-!
# Testing exterior forms by finitely many ellipsoids

The trace pairing is positive definite on the span of the tests,
which consists of symmetric operators. Thus each quadratic evaluation
is represented on that space by a finite linear combination of tests.
-/

open Set
open scoped RealInnerProductSpace

namespace Dar.Boundary.Ellipsoid
open Competitor ContinuousLinearMap

set_option synthInstance.maxHeartbeats 165000
set_option maxHeartbeats 650000
variable {n k : ℕ} {u : U n} {X : CurvatureOp n k}

private theorem symmetric_mem (h : X ∈ testSpace u k) : X.toLinearMap.IsSymmetric := by
  induction h using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨T,hT,rfl⟩ := hx
    exact Wedge.symmetric (radius_positive (nonzero hT u)).isSymmetric k
  | zero => exact LinearMap.IsSymmetric.zero
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul c _ _ ha => exact ha.smul (c := c) (by simp)

private theorem vanishes (h : X ∈ testSpace u k) (hp : pair X X = 0) : X = 0 := by
  let b := stdOrthonormalBasis ℝ (Blade n k)
  have hh (v : Blade n k) : ⟪v,(X.comp X) v⟫ = ‖X v‖^2 := by
    rw [comp_apply,← real_inner_self_eq_norm_sq]
    exact (symmetric_mem h v (X v)).symm
  rw [pair,TauCeti.traceCLM_apply,LinearMap.trace_eq_sum_inner _ b] at hp
  simp only [coe_coe,hh] at hp
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hp
  have hv (i) : X (b i) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (hz i (Finset.mem_univ i)))
  apply ContinuousLinearMap.ext
  intro y
  rw [← b.sum_repr y]
  simp only [map_sum,map_smul,hv,smul_zero,Finset.sum_const_zero,zero_apply]

private theorem represent {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (S : Submodule ℝ M) (B : M →ₗ[ℝ] Module.Dual ℝ M)
    (h : ∀ X ∈ S, B X X = 0 → X = 0) (f : Module.Dual ℝ M) :
    ∃ H ∈ S, ∀ Y ∈ S, f Y = B H Y := by
  let b : S →ₗ[ℝ] Module.Dual ℝ S :=
    { toFun := fun X => (B X.val).comp S.subtype
      map_add' := fun X Y => by simp only [Submodule.coe_add,map_add,LinearMap.add_comp]
      map_smul' := fun c X => by simp only [Submodule.coe_smul,map_smul,LinearMap.smul_comp,
        RingHom.id_apply] }
  have hi : Function.Injective b := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro X hx
    exact Subtype.ext (h X.val X.property (DFunLike.congr_fun hx X))
  have hs : Function.Surjective b :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hi
  obtain ⟨H,hH⟩ := hs (f.comp S.subtype)
  exact ⟨H.val,H.property,fun Y hY => (DFunLike.congr_fun hH ⟨Y,hY⟩).symm⟩

private noncomputable def traceForm :
    CurvatureOp n k →ₗ[ℝ] Module.Dual ℝ (CurvatureOp n k) where
  toFun X := {
    toFun := fun Y => pair X Y
    map_add' := fun Y Z => by simp only [pair,comp_add,map_add]
    map_smul' := fun c Y => by simp only [pair,comp_smul,map_smul,RingHom.id_apply] }
  map_add' X Y := by
    apply LinearMap.ext
    intro Z
    change pair (X + Y) Z = pair X Z + pair Y Z
    simp only [pair,add_comp,map_add]
  map_smul' c X := by
    apply LinearMap.ext
    intro Z
    change pair (c • X) Z = c • pair X Z
    simp only [pair,smul_comp,map_smul]

private theorem represents (u : U n) (v : Blade n k) :
    ∃ H ∈ testSpace u k, ∀ Y ∈ testSpace u k, ⟪Y v,v⟫ = pair H Y := by
  let ev : Module.Dual ℝ (CurvatureOp n k) :=
    { toFun := fun X => ⟪X v,v⟫
      map_add' := fun X Y => by simp only [add_apply,inner_add_left]
      map_smul' := fun c X => by
        simp only [smul_apply,RingHom.id_apply,smul_eq_mul]
        exact real_inner_smul_left _ _ _ }
  exact represent (M := CurvatureOp n k) (testSpace u k) traceForm (fun _ => vanishes) ev

theorem exists_decomposition (u : U n) (v : Blade n k) :
    ∃ (m : ℕ) (T : Fin m → E n →L[ℝ] E n) (a : Fin m → ℝ),
      (∀ i, Function.Injective (T i)) ∧ ∀ A : E n →L[ℝ] E n, A.IsPositive → A u.val = 0 →
        ⟪exteriorPower.map k A.toLinearMap v,v⟫ =
          ∑ i, a i * pair (test (T i) k u)
            (exteriorPower.map k A.toLinearMap).toContinuousLinearMap := by
  classical
  obtain ⟨H,hH,he⟩ := represents u v
  obtain ⟨f,s,hs,_,h⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hH
  choose T hT ht using fun i : s => hs i.property
  let e := (Fintype.equivFin s).symm
  refine ⟨_,fun i => T (e i),fun i => f (e i),fun i => hT _,?_⟩
  intro A hA hu
  let Y := (exteriorPower.map k A.toLinearMap).toContinuousLinearMap
  let g : CurvatureOp n k →ₗ[ℝ] ℝ :=
    { toFun := fun X => pair X Y
      map_add' := fun X Z => by simp only [pair,add_comp,map_add]
      map_smul' := fun c X => by simp only [pair,smul_comp,map_smul,RingHom.id_apply] }
  change ⟪Y v,v⟫ = _
  rw [he Y (exterior_mem u k hA hu)]
  change g H = _
  rw [← h,map_sum,← Finset.sum_attach]
  symm
  apply Fintype.sum_equiv e
  intro i
  rw [ht,map_smul,smul_eq_mul]
  rfl

end Dar.Boundary.Ellipsoid
