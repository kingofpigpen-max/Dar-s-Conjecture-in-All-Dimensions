module

public import Dar.FormChange

@[expose] public section

/-!
# Flux as a differential form

Insert the vector of flux components into the coordinate volume form
and divide by the parallel density. The resulting form has the same
signed component formula in every invertible frame.
-/

open Module TauCeti ContinuousLinearMap
open scoped RealInnerProductSpace

namespace Dar.Forms

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {k n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)

def chartVolume : Form V (n+1) := AlternatingMap.toContinuousAlternatingMap b.toBasis.det

theorem chartVolume_apply (z : Fin (n+1) → V) :
    chartVolume b z = b.toBasis.det z := by
  rw [chartVolume,AlternatingMap.coe_toContinuousAlternatingMap]

theorem chartVolume_eval : chartVolume b b = 1 := by
  rw [chartVolume_apply]
  exact b.toBasis.det_self

theorem chartVolume_pullback (A : V →L[ℝ] V) (z : Fin (n+1) → V) :
    chartVolume b (A ∘ z) = (components b A).det * chartVolume b z := by
  have he : components b A = LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply,← Module.Basis.coord_apply,b.toBasis_coord_real]
    rfl
  rw [he,LinearMap.det_toMatrix,chartVolume_apply,chartVolume_apply]
  exact b.toBasis.det_comp A.toLinearMap z

theorem chartVolume_update (v : V) (i : Fin (n+1)) :
    chartVolume b (Function.update b i v) = ⟪b i,v⟫ := by
  have h : b.toBasis.det.toMultilinearMap.toLinearMap b i = b.toBasis.coord i := by
    apply b.toBasis.ext
    intro j
    simp only [MultilinearMap.toLinearMap_apply,
      b.coe_toBasis,b.toBasis_coord_real,innerₗ_apply_apply,orthonormal_iff_ite.mp b.orthonormal]
    by_cases hij : i = j
    · subst j
      rw [Function.update_eq_self,ite_eq_left rfl]
      exact b.toBasis.det_self
    rw [ite_eq_right hij]
    exact b.toBasis.det.map_eq_zero_of_eq _ (by simp [Ne.symm hij]) hij
  rw [b.toBasis_coord_real] at h
  rw [chartVolume_apply]
  exact LinearMap.congr_fun h v

theorem chartVolume_insert (v : V) (i : Fin (n+1)) :
    (-1 : ℝ) ^ i.val * (chartVolume b).curryLeft v (i.removeNth b) = ⟪b i,v⟫ := by
  have h := b.toBasis.det.map_insertNth i v (i.removeNth b)
  rw [Fin.insertNth_removeNth,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] at h
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,chartVolume_apply]
  exact h.symm.trans ((chartVolume_apply b _).symm.trans (chartVolume_update b v i))

theorem chartVolume_insert_pullback {A : V →L[ℝ] V} (ha : A.IsInvertible)
    (v : V) (i : Fin (n+1)) :
    (-1 : ℝ) ^ i.val * (((chartVolume b).curryLeft v).compContinuousLinearMap A)
      (i.removeNth b) = (components b A).det * ⟪b i,A.inverse v⟫ := by
  rw [← chartVolume_insert b (A.inverse v),ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply,ContinuousAlternatingMap.curryLeft_apply_apply]
  have he : Matrix.vecCons v (A ∘ i.removeNth b) =
      A ∘ Matrix.vecCons (A.inverse v) (i.removeNth b) := by
    funext j
    cases j using Fin.cases <;> simp [ha.self_apply_inverse]
  rw [he,chartVolume_pullback]
  ring

def fluxForm (ρ : ℝ) (M : V →L[ℝ] V) (α : Form V (k+1)) (D : V →ₗ[ℝ] Form V (k+1)) :
    Form V n := ρ⁻¹ • (chartVolume b).curryLeft (fluxVector b M α D)

theorem fluxForm_change {ρ : ℝ} (hρ : ρ ≠ 0) (M : V →L[ℝ] V)
    (α : Form V (k+1)) (D : V →ₗ[ℝ] Form V (k+1)) {A : V →L[ℝ] V}
    (ha : A.IsInvertible) (i : Fin (n+1)) :
    ρ * (components b A).det * ((-1 : ℝ) ^ i.val *
      ((fluxForm b ρ M α D).compContinuousLinearMap A) (i.removeNth b)) =
    weightedFlux b ((adjoint A).comp (M.comp A)) (α.compContinuousLinearMap A)
      (fun j => (D (A (b j))).compContinuousLinearMap A) i := by
  rw [weightedFlux_change b M α D ha]
  change ρ * (components b A).det * ((-1 : ℝ)^i.val * (ρ⁻¹ *
    (((chartVolume b).curryLeft (fluxVector b M α D)).compContinuousLinearMap A) (i.removeNth b))) = _
  have h := chartVolume_insert_pullback b ha (fluxVector b M α D) i
  calc
    _ = (components b A).det * ((-1 : ℝ)^i.val *
        (((chartVolume b).curryLeft (fluxVector b M α D)).compContinuousLinearMap A)
          (i.removeNth b)) := by field_simp
    _ = _ := by rw [h]; ring

end

end Dar.Forms
