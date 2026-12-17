module

public import Dar.NormalMetric
public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume

@[expose] public section

/-!
# The period pairing on the normal sphere

The norm of the complementary test is bounded on its support. The
estimate for the wedge gives a single constant independent of the
representative of the tested class.
-/

open TauCeti Bundle Module TopologicalSpace MeasureTheory Set Filter Metric exteriorPower
open scoped Manifold RealInnerProductSpace ContDiff Topology

namespace Dar.Vanishing
open Forms

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m k l : ℕ} [Fact (finrank ℝ V = m+1)] {A : Opens (RadialSphere V)}
  (o : TauCeti.Manifold.Orientation (𝓡 m) A (Fin (k+l)))

def pairing (η : closedForms (𝓡 m) A k) (ψ : closedForms (𝓡 m) A l) :=
  RoughForm.wedge (η.val : RoughForm (𝓡 m) A ℝ k) (ψ.val : RoughForm (𝓡 m) A ℝ l)

def density (η : closedForms (𝓡 m) A k) (ψ : closedForms (𝓡 m) A l) :=
  volumeCoefficient o rfl (pairing η ψ)
omit [FiniteDimensional ℝ V] in
theorem density_continuous (η : closedForms (𝓡 m) A k) (ψ : closedForms (𝓡 m) A l) :
    Continuous (density o η ψ) := by
  apply continuous_coefficient
  exact (η.val.isSmoothForm.of_le (by simp : (0 : WithTop ℕ∞) ≤ ∞)).wedge
    (ψ.val.isSmoothForm.of_le (by simp : (0 : WithTop ℕ∞) ≤ ∞))

theorem density_bound (hk : 1 ≤ k) (η : closedForms (𝓡 m) A k)
    (ψ : closedForms (𝓡 m) A l) (u : A) :
    |density o η ψ u| ≤ (k+l).choose k *
      (ambientBound V k * ‖normalVector η u.val‖) *
      (ambientBound V l * ‖normalVector ψ u.val‖) := by
  have hp : 0 < k+l := by omega
  have hdim := (o.fact_finrank_tangentSpace u).out
  let b := (o.orientationAt u).finOrthonormalBasis hp hdim
  have hb := (o.orientationAt u).finOrthonormalBasis_orientation hp hdim
  have he := coefficient_apply o rfl (pairing η ψ) u b
  rw [riemannianVolumeForm_apply_orthonormal o u b hb,mul_one] at he
  change |volumeCoefficient o rfl (pairing η ψ) u| ≤ _
  rw [← he,← Real.norm_eq_abs]
  refine ((pairing η ψ u).le_opNorm _).trans ?_
  simp only [Function.comp_apply,Fin.cast_eq_self,OrthonormalBasis.norm_eq_one,
    Finset.prod_const_one,mul_one]
  let f := (η.val : RoughForm (𝓡 m) A ℝ k) u
  let g := (ψ.val : RoughForm (𝓡 m) A ℝ l) u
  have hfg : pairing η ψ u = f.wedge g := by
    ext z
    rw [pairing,RoughForm.wedge_def,RoughForm.wedgeWith_apply',ContinuousAlternatingMap.wedge_def]
  rw [hfg]
  exact (ContinuousAlternatingMap.norm_wedge_le f g).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (normalVector_bound η u) (Nat.cast_nonneg _))
      (normalVector_bound ψ u) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (by unfold ambientBound; positivity)))
omit [FiniteDimensional ℝ V] in
theorem density_support (η : closedForms (𝓡 m) A k) (ψ : closedForms (𝓡 m) A l) :
    Function.support (density o η ψ) ⊆
      tsupport (α := EuclideanSpace ℝ (Fin m) [⋀^Fin l]→L[ℝ] ℝ) ψ.val.val := by
  intro u hu
  apply subset_tsupport
  intro hz
  have he : pairing η ψ u = 0 := by
    ext z
    rw [pairing,RoughForm.wedge_apply]
    simp [show (ψ.val : RoughForm (𝓡 m) A ℝ l) u = 0 from hz]
  apply hu
  simp [density,volumeCoefficient,RoughForm.hodgeStar_apply,he]

variable [MeasurableSpace V] [BorelSpace V]

theorem pairing_integral (η : closedForms (𝓡 m) A k) (ψ : closedForms (𝓡 m) A l)
    {S : Set A} (hS : IsCompact S) (hs : Function.support (density o η ψ) ⊆ S) :
    integralTopForm o (pairing η ψ) =
      ∫ u in S, density o η ψ u ∂riemannianVolume (𝓡 m) A := by
  have hc : HasCompactSupport (density o η ψ) :=
    hS.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hs hS.isClosed)
  have he : pairing η ψ = (fun u => density o η ψ u • riemannianVolumeForm o u) := by
    funext u
    ext z
    rw [ContinuousAlternatingMap.smul_apply,smul_eq_mul]
    simpa only [Function.comp_def,Fin.cast_eq_self,density] using! coefficient_apply o rfl (pairing η ψ) u z
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => not_not.mp
    (mt (@hs u) hu)),he,integralTopForm_smul_riemannianVolumeForm o
      (density_continuous o η ψ) hc]

end

end Dar.Vanishing
