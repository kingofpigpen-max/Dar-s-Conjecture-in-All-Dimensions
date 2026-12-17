module

public import Dar.Bodies
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# A linear normalization of a compact convex set

Maximize the absolute determinant of a tuple chosen from the set.
Cramer's rule bounds every coordinate in the resulting basis by one.
If the origin also belongs to the set, the coordinate image contains
the standard simplex, hence the cube of side 1/n based at the origin.
The norm on Space n is the supremum norm.
-/

open MeasureTheory Set Module

namespace Dar

variable {n : ℕ}

/-- A basis in S for which all coordinate functionals have absolute
value at most one on S. The origin need not be interior. -/
private theorem maximal_frame {S : Set (Space n)} (hk : IsCompact S)
    (hi : (interior S).Nonempty) :
    ∃ b : Basis (Fin n) ℝ (Space n), (∀ i, b i ∈ S) ∧
      ∀ x ∈ S, ∀ i, ‖b.coord i x‖ ≤ 1 := by
  have hspan : Submodule.span ℝ S = ⊤ :=
    Submodule.eq_top_of_nonempty_interior' _ (hi.mono (interior_mono Submodule.subset_span))
  have hw := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  have hdim : finrank ℝ (Submodule.span ℝ S) = n := by
    rw [hspan, finrank_top, finrank_pi, Fintype.card_fin]
  rw [hdim, hspan] at hw
  obtain ⟨w, hwS, hws, hwi⟩ := hw
  let e := Pi.basisFun ℝ (Fin n)
  let T : Set (Fin n → Space n) := univ.pi (fun _ => S)
  let f : (Fin n → Space n) → ℝ := fun v => ‖e.det v‖
  have hT : IsCompact T := isCompact_univ_pi fun _ => hk
  have hwT : w ∈ T := mem_univ_pi.mpr hwS
  have hcont : Continuous f := by
    simp only [f, e.det_apply]
    exact e.continuous_toMatrix.matrix_det.norm
  obtain ⟨v, hv, hmax⟩ := hT.exists_isMaxOn ⟨w, hwT⟩ hcont.continuousOn
  have hw₀ : e.det w ≠ 0 := (e.is_basis_iff_det.mp ⟨hwi, hws⟩).ne_zero
  have hv₀ : 0 < ‖e.det v‖ := (norm_pos_iff.mpr hw₀).trans_le (hmax hwT)
  obtain ⟨hli, hsp⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hv₀))
  let b := Basis.mk hli hsp.ge
  refine ⟨b, fun i => ?_, fun x hx i => ?_⟩
  · rw [show b i = v i from Basis.mk_apply hli hsp.ge i]
    exact hv i (mem_univ i)
  · have hmem : Function.update v i x ∈ T := by
      intro j _
      by_cases hji : j = i
      · subst j
        simpa using hx
      · rw [Function.update_of_ne hji]
        exact hv j (mem_univ j)
    have hcramer : e.det v * b.coord i x = e.det (Function.update v i x) := by
      have h := e.det_smul_mk_coord_eq_det_update hli hsp.ge i
      exact DFunLike.congr_fun h x
    have hle : ‖e.det (Function.update v i x)‖ ≤ ‖e.det v‖ := hmax hmem
    rw [← hcramer, norm_mul] at hle
    exact le_of_mul_le_mul_left (hle.trans_eq (mul_one _).symm) hv₀

/-- Every point of the small cube is an average of n points on the
segments from the origin to the coordinate vectors. -/
private theorem cube_subset (hn : 0 < n) {T : Set (Space n)}
    (hc : Convex ℝ T) (h₀ : 0 ∈ T) (he : ∀ i, Pi.basisFun ℝ (Fin n) i ∈ T) :
    Icc (0 : Space n) (fun _ => (n : ℝ)⁻¹) ⊆ T := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let e := Pi.basisFun ℝ (Fin n)
  intro x hx
  have hw : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn'.ne']
  have hm (i : Fin n) : ((n : ℝ) * x i) • e i ∈ T := by
    apply hc.smul_mem_of_zero_mem h₀ (he i)
    exact ⟨mul_nonneg hn'.le (hx.1 i),
      (mul_le_mul_of_nonneg_left (hx.2 i) hn'.le).trans_eq (mul_inv_cancel₀ hn'.ne')⟩
  have h := hc.sum_mem (fun _ _ => (inv_pos.mpr hn').le) hw (fun i _ => hm i)
  have hsum : (∑ i, (n : ℝ)⁻¹ • (((n : ℝ) * x i) • e i)) = x := by
    simp only [smul_smul, inv_mul_cancel_left₀ hn'.ne']
    simpa only [e, Pi.basisFun_repr] using e.sum_repr x
  exact hsum ▸ h

/-- A uniform lower volume bound and a uniform bound in the sup norm,
obtained by a single invertible linear map. -/
theorem exists_round_image (hn : 0 < n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set (Space n), IsCompact S → Convex ℝ S →
      (interior S).Nonempty → (0 : Space n) ∈ S →
      ∃ e : Space n ≃L[ℝ] Space n, δ ≤ volume.real (e '' S) ∧ ∀ x ∈ S, ‖e x‖ ≤ 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨((n : ℝ)⁻¹) ^ n, pow_pos (inv_pos.mpr hn') _, ?_⟩
  intro S hk hc hi h₀
  obtain ⟨b, hb, hbound⟩ := maximal_frame hk hi
  let e := b.equivFun.toContinuousLinearEquiv
  have he : ∀ i, Pi.basisFun ℝ (Fin n) i ∈ e '' S := by
    intro i
    refine ⟨b i, hb i, ?_⟩
    funext j
    change b.equivFun (b i) j = _
    simp only [b.equivFun_self, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  have hm : Icc (0 : Space n) (fun _ => (n : ℝ)⁻¹) ⊆ e '' S :=
    cube_subset hn (hc.linear_image e.toLinearEquiv.toLinearMap) ⟨0, h₀, map_zero e⟩ he
  refine ⟨e, ?_, fun x hx => ?_⟩
  · have hvol : volume.real (Icc (0 : Space n) (fun _ => (n : ℝ)⁻¹)) = ((n : ℝ)⁻¹) ^ n := by
      have hle : (0 : Space n) ≤ fun _ => (n : ℝ)⁻¹ := fun _ => (inv_pos.mpr hn').le
      rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
      simp
    exact hvol.symm.le.trans (measureReal_mono hm (hk.image e.continuous).measure_lt_top.ne)
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    exact hbound x hx i

end Dar
