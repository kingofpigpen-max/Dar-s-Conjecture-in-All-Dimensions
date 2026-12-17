module

public import Dar.SymmetricSections
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# Normalizing symmetric sections with prescribed horizontal action

Use a maximal determinant frame in the projection onto the vertical
space. Lift its vertices to the section. This leaves us free to prescribe
the horizontal part of the normalizing map exactly.
-/

open Set Module
open scoped RealInnerProductSpace

namespace Dar.Sections

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

private theorem frame {S : Set Y} (hk : IsCompact S) (hi : (interior S).Nonempty) :
    ∃ b : Basis (Fin (finrank ℝ Y)) ℝ Y, (∀ i, b i ∈ S) ∧
      ∀ y ∈ S, ∀ i, ‖b.coord i y‖ ≤ 1 := by
  have hs : Submodule.span ℝ S = ⊤ := Submodule.eq_top_of_nonempty_interior' _
    (hi.mono (interior_mono Submodule.subset_span))
  have hw := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  rw [hs,finrank_top] at hw
  obtain ⟨w,hws,hwsp,hwi⟩ := hw
  let e := finBasis ℝ Y
  let P := univ.pi (fun _ : Fin (finrank ℝ Y) => S)
  have hc : Continuous (fun v => ‖e.det v‖) := by
    simp only [e.det_apply]
    exact e.continuous_toMatrix.matrix_det.norm
  have hp : IsCompact P := isCompact_univ_pi fun _ => hk
  obtain ⟨v,hv,hm⟩ := hp.exists_isMaxOn ⟨w,mem_univ_pi.mpr hws⟩ hc.continuousOn
  have hd : 0 < ‖e.det v‖ := (norm_pos_iff.mpr
    (e.is_basis_iff_det.mp ⟨hwi,hwsp⟩).ne_zero).trans_le (hm (mem_univ_pi.mpr hws))
  obtain ⟨hl,hsp⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hd))
  let b := Basis.mk hl hsp.ge
  refine ⟨b,fun i => by rw [show b i = v i from Basis.mk_apply hl hsp.ge i]; exact hv _ trivial,?_⟩
  intro y hy i
  have hv' : Function.update v i y ∈ P := by
    intro k _
    by_cases h : k = i
    · simpa [h] using hy
    · rw [Function.update_of_ne h]
      exact hv k trivial
  have ht : e.det v * b.coord i y = e.det (Function.update v i y) :=
    DFunLike.congr_fun (e.det_smul_mk_coord_eq_det_update hl hsp.ge i) y
  have hm' : ‖e.det (Function.update v i y)‖ ≤ ‖e.det v‖ := hm hv'
  rw [← ht,norm_mul] at hm'
  exact le_of_mul_le_mul_left (hm'.trans_eq (mul_one _).symm) hd

variable {S : Set X}
omit [FiniteDimensional ℝ X] in
private theorem average_mem {n : ℕ} (hc : Convex ℝ S) (hz : (0:X) ∈ S)
    (hs : ∀ x ∈ S, -x ∈ S) {v : Fin n → X} (hv : ∀ i, v i ∈ S)
    {a : Fin n → ℝ} (ha : ∀ i, ‖a i‖ ≤ 1) :
    ((n:ℝ)+1)⁻¹ • (∑ i, a i • v i) ∈ S := by
  let b := fun i : Option (Fin n) => i.elim (0:X) (fun j => a j • v j)
  have hb (i : Option (Fin n)) : b i ∈ S := by
    cases i with
    | none => exact hz
    | some i =>
      change a i • v i ∈ S
      rcases le_total 0 (a i) with hi | hi
      · exact hc.smul_mem_of_zero_mem hz (hv i) ⟨hi,(le_abs_self _).trans (ha i)⟩
      · rw [← neg_smul_neg]
        exact hc.smul_mem_of_zero_mem hz (hs _ (hv i)) ⟨neg_nonneg.mpr hi,(neg_le_abs _).trans (ha i)⟩
  have hw : ∑ _ : Option (Fin n), ((n:ℝ)+1)⁻¹ = 1 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one,mul_inv_cancel₀ (by positivity)]
  have hh := hc.sum_mem (fun _ _ => by positivity) hw (fun i _ => hb i)
  simpa [Fintype.sum_option,b,Finset.smul_sum] using hh

private theorem transverse_frame (P : X →L[ℝ] Y) (hp : Function.Surjective P)
    (hk : IsCompact S) (hc : Convex ℝ S) (hs : ∀ x ∈ S, -x ∈ S) (hz : (0:X) ∈ interior S) :
    let N := (finrank ℝ Y : ℝ)+1
    ∃ T : Y →L[ℝ] X, (∀ v, P (T v) = 0 → v = 0) ∧
      (∀ v, ‖v‖ ≤ 1 → N⁻¹ • T v ∈ S) ∧
      (∀ v, P (T v) ∈ P '' S → ‖v‖ ≤ N ∧ N⁻¹ • T v ∈ S) := by
  have hi : (interior (P '' S)).Nonempty := ⟨P 0,
    (P.isOpenMap hp).image_interior_subset _ ⟨0,hz,rfl⟩⟩
  obtain ⟨b,hb,hb'⟩ := frame (hk.image P.continuous) hi
  choose v hv hv' using hb
  let e := stdOrthonormalBasis ℝ Y
  let T : Y →L[ℝ] X := ∑ i, (innerSL ℝ (e i)).smulRight (v i)
  have ht (z : Y) : T z = ∑ i, e.repr z i • v i := by
    simp only [T,sum_apply,ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply,OrthonormalBasis.repr_apply_apply]
  have he (z : Y) (i) : b.coord i (P (T z)) = e.repr z i := by
    simp only [ht,map_sum,map_smul,hv',Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
    simp
  refine ⟨T,?_,?_,?_⟩
  · intro z hz
    apply e.repr.injective
    ext i
    rw [← he,hz,map_zero,map_zero]
    rfl
  · intro z h
    rw [ht]
    apply average_mem hc (interior_subset hz) hs hv
    intro i
    rw [e.repr_apply_apply]
    simpa [e.norm_eq_one] using (norm_inner_le_norm (𝕜 := ℝ) (e i) z).trans
      (by rw [e.norm_eq_one,one_mul]; exact h)
  · intro z h
    have ha (i) : ‖e.repr z i‖ ≤ 1 := by rw [← he]; exact hb' _ h i
    refine ⟨?_,by rw [ht]; exact average_mem hc (interior_subset hz) hs hv ha⟩
    calc
      ‖z‖ = ‖∑ i, e.repr z i • e i‖ := by rw [e.sum_repr]
      _ ≤ ∑ i, ‖e.repr z i • e i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin (finrank ℝ Y), (1:ℝ) := Finset.sum_le_sum fun i _ => by
        simpa [norm_smul,e.norm_eq_one] using ha i
      _ ≤ _ := by simp

structure Round (E : Submodule ℝ X) (S : Set X) (h α C : ℝ) (L : X ≃L[ℝ] X) : Prop where
  horizontal : ∀ y ∈ E, L y = Real.sqrt h • y
  inner : ∀ z, ‖z‖ ≤ α → L z ∈ S
  outer : ∀ z, L z ∈ S → ‖z‖ ≤ C

/-- The two constants depend only on the horizontal bounds and dimension. -/
theorem exists_round (E : Submodule ℝ X) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ (h : ℝ), 0 < h → ∀ S : Set X, IsCompact S → Convex ℝ S →
      (∀ x ∈ S, -x ∈ S) → (0:X) ∈ interior S →
      (∀ y ∈ E, ‖y‖ ≤ r → Real.sqrt h • y ∈ S) →
      (∀ y ∈ E, Real.sqrt h • y ∈ S → ‖y‖ ≤ R) →
      ∃ L : X ≃L[ℝ] X, Round E S h α C L := by
  let P := Eᗮ.orthogonalProjectionOnto
  let N := (finrank ℝ Eᗮ : ℝ) + 1
  have hn : 1 ≤ N := by unfold N; simp
  have hn' : 0 < N := zero_lt_one.trans_le hn
  let α := min r N⁻¹ / 2
  have hα : 0 < α := by unfold α; positivity
  have hα₁ : 2 * α ≤ r := by unfold α; linarith [min_le_left r N⁻¹]
  have hα₂ : 2 * α ≤ N⁻¹ := by unfold α; linarith [min_le_right r N⁻¹]
  refine ⟨α,2*N*R+N,hα,by positivity,?_⟩
  intro h hh S hk hc hs hz hi ho
  have hp : Function.Surjective P := fun y =>
    ⟨y.val,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _⟩
  obtain ⟨T,ht,ht',ht''⟩ := transverse_frame P hp hk hc hs hz
  let L : X →L[ℝ] X := Real.sqrt h • E.starProjection + T.comp P
  have he (z : X) : L z = Real.sqrt h • E.starProjection z + T (P z) := rfl
  have hp₀ (y : X) (hy : y ∈ E) : P y = 0 :=
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (Submodule.le_orthogonal_orthogonal _ hy)
  have he' (z : X) : P (L z) = P (T (P z)) := by
    rw [he,map_add,map_smul,hp₀ _ (E.starProjection_apply_mem _),smul_zero,zero_add]
  have hhor (z : X) (hz' : z ∈ E) : L z = Real.sqrt h • z := by
    rw [he,hp₀ _ hz',map_zero,add_zero,Submodule.starProjection_apply]
    exact congrArg (Real.sqrt h • ·) (congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨z,hz'⟩ : E)))
  have inj : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z h₀
    change L z = 0 at h₀
    have hpz : P z = 0 := ht _ (by rw [← he',h₀,map_zero])
    have hzz : E.starProjection z = z := by
      have h₁ : E.starProjection z + (P z).val = z :=
        Submodule.starProjection_add_starProjection_orthogonal z
      simpa only [hpz,Submodule.coe_zero,add_zero] using h₁
    rw [hhor z (hzz ▸ E.starProjection_apply_mem z)] at h₀
    exact (smul_eq_zero.mp h₀).resolve_left (Real.sqrt_pos.mpr hh).ne'
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  refine ⟨e,hhor,?_,?_⟩
  · intro z h
    have h₁ := hi _ (E.smul_mem (2:ℝ) (E.starProjection_apply_mem z)) (by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact (mul_le_mul_of_nonneg_left ((E.norm_starProjection_apply_le _).trans h)
        (by norm_num : (0:ℝ) ≤ 2)).trans hα₁)
    have h₂ : ‖(2*N) • P z‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*N),mul_comm (2*N),← mul_assoc,
        ← le_div_iff₀ hn',one_div,mul_comm]
      exact (mul_le_mul_of_nonneg_left ((Eᗮ.norm_orthogonalProjectionOnto_apply_le z).trans h)
        (by norm_num : (0:ℝ) ≤ 2)).trans hα₂
    have h₃ := ht' _ h₂
    change N⁻¹ • T ((2*N) • P z) ∈ S at h₃
    rw [map_smul,smul_smul,show N⁻¹ * (2*N) = 2 by field_simp] at h₃
    change L z ∈ S
    rw [he]
    convert hc h₁ h₃ (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num) using 1
    module
  · intro z hzL
    change L z ∈ S at hzL
    obtain ⟨h₁,h₂⟩ := ht'' (P z) (by rw [← he']; exact mem_image_of_mem P hzL)
    have h₃ := hc.smul_mem_of_zero_mem (interior_subset hz) hzL
      (show N⁻¹ ∈ Icc (0:ℝ) 1 from ⟨(inv_pos.mpr hn').le,inv_le_one_of_one_le₀ hn⟩)
    have h₄ := hc h₃ (hs _ h₂) (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    have h₅ : Real.sqrt h • ((2*N)⁻¹ • E.starProjection z) ∈ S := by
      rw [he] at h₄
      change (1/2:ℝ) • (N⁻¹ • (_ + _)) + (1/2:ℝ) • -(N⁻¹ • T (P z)) ∈ S at h₄
      convert h₄ using 1
      rw [mul_inv]
      module
    have h₆ := ho _ (E.smul_mem _ (E.starProjection_apply_mem z)) h₅
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2*N)⁻¹),
      inv_mul_le_iff₀ (by positivity : 0 < 2*N)] at h₆
    have ht : E.starProjection z + (P z).val = z :=
      Submodule.starProjection_add_starProjection_orthogonal z
    exact (congrArg norm ht.symm).trans_le ((norm_add_le _ _).trans (add_le_add h₆ h₁))

end Dar.Sections
