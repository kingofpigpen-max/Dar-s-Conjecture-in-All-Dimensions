module

public import Dar.CommonCharts
public import Dar.PerturbedDensity

@[expose] public section

/-!
# The comparison in degree zero

In exterior degree zero the curvature operator is the identity
at every point. The comparison is therefore a weighted scalar
consequence of Brunn–Minkowski for surface area densities.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary
open Competitor Perturbed

variable {n r : ℕ} {w : ℝ}

theorem curvature_degree_zero (A : ConvexBody (E n)) (x : E n) : curvature A 0 x = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change exteriorPower.map 0 (shape A x).toLinearMap v = v
  have hv : v ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ 0 (M := E n))) :=
    by simp [exteriorPower.ιMulti_span]
  induction hv using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,ha,hb]
  | smul c a _ ha => rw [map_smul,ha]
  | mem a ha =>
    obtain ⟨g,rfl⟩ := ha
    rw [exteriorPower.map_apply_ιMulti]
    exact congrArg _ (Subsingleton.elim _ _)

private theorem scalar_mean {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hw : w ∈ Ioo (0:ℝ) 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (v : V) :
    GeometricMean.mean w (fun x : V => a*⟪x,x⟫) (fun x => b*⟪x,x⟫) v =
      a^(1-w)*b^w * ⟪v,v⟫ := by
  let e := stdOrthonormalBasis ℝ V
  let T := e.repr.toLinearEquiv.toLinearMap
  have hh (c : ℝ) (x : V) : c*⟪x,x⟫ = ∑ i, (T x i)^2*c := by
    rw [← Finset.sum_mul,real_inner_self_eq_norm_sq,mul_comm]
    congr 1
    simpa only [T,LinearEquiv.coe_coe,LinearIsometryEquiv.coe_toLinearEquiv,
      OrthonormalBasis.repr_apply_apply] using (e.sum_sq_inner_right x).symm
  rw [GeometricMean.diagonal_euclidean hw T e.repr.surjective
    (fun _ => ha) (fun _ => hb) (hh a) (hh b),hh]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem scalar_weight (hw : w ∈ Ioo (0:ℝ) 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 < r) :
    a^(1-w)*b^w ≤ c w ^ r * (a ^ (r:ℝ)⁻¹ + b ^ (r:ℝ)⁻¹)^r := by
  have hx := sub_pos.mpr hw.2
  have hu := hw.1
  let A := a^(r:ℝ)⁻¹
  let B := b^(r:ℝ)⁻¹
  have hA : 0 ≤ A := Real.rpow_nonneg ha _
  have hB : 0 ≤ B := Real.rpow_nonneg hb _
  have hm := Real.geom_mean_le_arith_mean2_weighted hx.le hu.le
    (div_nonneg hA hx.le) (div_nonneg hB hu.le) (sub_add_cancel _ _)
  rw [mul_div_cancel₀ _ hx.ne',mul_div_cancel₀ _ hu.ne',
    Real.div_rpow hA hx.le,Real.div_rpow hB hu.le,div_mul_div_comm,
    div_le_iff₀ (by positivity),mul_comm ((1-w)^(1-w)),mul_comm (A+B)] at hm
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ A^(1-w)*B^w) hm r
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hA,← Real.rpow_mul_natCast hB,
    mul_comm (1-w) (r : ℝ),mul_comm w (r : ℝ),Real.rpow_natCast_mul hA,
    Real.rpow_natCast_mul hB,show A^r = a from Real.rpow_inv_natCast_pow ha hr.ne',
    show B^r = b from Real.rpow_inv_natCast_pow hb hr.ne'] at hh
  exact hh

private theorem scalar_smul_id {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : ℝ) (x : V) : ⟪(c • (1 : V →L[ℝ] V)) x,x⟫ = c*⟪x,x⟫ := by
  rw [smul_apply,one_apply_eq_self,real_inner_smul_left]

variable [NeZero n] {K L A B : ConvexBody (E n)}
  {η : Measure (U n)} [IsFiniteMeasure η] {X Y D : U n → CurvatureOp n 0}

theorem density_degree_zero (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (ha : (joint K).map Prod.fst ≪ η) (hx : CurvatureDensity η K A 0 X) :
    ∀ᵐ u ∂η, X u = dens (surface K) η u • (1 : CurvatureOp n 0) := by
  have := joint_finite hn hi
  have hf : IsFiniteMeasure (surface K) := Perturbed.finite_surface K
  have hleb : (surface K).HaveLebesgueDecomposition η :=
    Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hb : surface K ≪ η := by rw [joint_fst hn hi] at ha; exact ha
  apply hx.unique
  refine ⟨hx.source,(integrable_rnDeriv_smul_iff (f := fun _ => (1 : CurvatureOp n 0)) hb).mpr
    (integrable_const _),?_⟩
  intro s hs
  simp only [dens,curvature_degree_zero]
  rw [setIntegral_rnDeriv_smul (f := fun _ => (1 : CurvatureOp n 0)) hb hs,
    setIntegral_const,setIntegral_const,surface,← joint_fst hn hi,
    Measure.real,Measure.map_apply measurable_fst hs]
  rfl

omit [NeZero n] in
theorem surface_root' (hr : 0 < r) (hn : r+1 = n)
    (hi : (interior (K : Set (E n))).Nonempty) (hj : (interior (L : Set (E n))).Nonempty)
    (ha : surface K ≪ η) (hb : surface L ≪ η) (hd : surface (K+L) ≪ η) :
    ∀ᵐ u ∂η, (dens (surface K) η u ^ (r:ℝ)⁻¹ + dens (surface L) η u ^ (r:ℝ)⁻¹)^r ≤
      dens (surface (K+L)) η u := by
  subst n
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := hj
  have h₀ : (0 : E (r+1)) ∈ interior (↑(-x +ᵥ K) : Set (E (r+1))) := by
    rw [coe_vadd,interior_vadd]
    exact ⟨x,hx,neg_add_cancel _⟩
  have h₁ : (0 : E (r+1)) ∈ interior (↑(-y +ᵥ L) : Set (E (r+1))) := by
    rw [coe_vadd,interior_vadd]
    exact ⟨y,hy,neg_add_cancel _⟩
  have h := surface_root hr h₀ h₁ η
  simp only [Selection.sum_translate,surface,areaMeasure_vadd] at h
  exact h ha hb hd

theorem mean_degree_zero (hw : w ∈ Ioo (0:ℝ) 1) (hr : 0 < r) (hn : r+1 = n)
    (hi : (interior (K : Set (E n))).Nonempty) (hj : (interior (L : Set (E n))).Nonempty)
    (ha : (joint K).map Prod.fst ≪ η) (hb : (joint L).map Prod.fst ≪ η)
    (hc : (joint (K+L)).map Prod.fst ≪ η)
    (hx : CurvatureDensity η K A 0 X) (hy : CurvatureDensity η L B 0 Y)
    (hd : CurvatureDensity η (K+L) (A+L) 0 D) :
    ∀ᵐ u ∂η, ∀ x : Blade n 0,
      GeometricMean.mean w (fun y => ⟪X u y,y⟫) (fun y => ⟪Y u y,y⟫) x ≤
        c w ^ r * ⟪D u x,x⟫ := by
  have hn' : 2 ≤ n := by omega
  have hiD := Ellipsoid.full_add hi L
  have hh := density_degree_zero hn' hi ha hx
  have hh' := density_degree_zero hn' hj hb hy
  have hh'' := density_degree_zero hn' hiD hc hd
  rw [joint_fst hn' hi] at ha
  rw [joint_fst hn' hj] at hb
  rw [joint_fst hn' hiD] at hc
  have h := surface_root' hr hn hi hj ha hb hc
  filter_upwards [hh,hh',hh'',h] with u hu hv hz h₀ x
  have hm (M : ConvexBody (E n)) : 0 ≤ dens (surface M) η u := ENNReal.toReal_nonneg
  simp only [hu,hv,hz,scalar_smul_id]
  rw [scalar_mean hw (hm K) (hm L),← mul_assoc]
  have hp : 0 ≤ c w := mul_nonneg (Real.rpow_nonneg hw.1.le _)
    (Real.rpow_nonneg (sub_nonneg.mpr hw.2.le) _)
  exact mul_le_mul_of_nonneg_right ((scalar_weight hw (hm K) (hm L) hr).trans
    (mul_le_mul_of_nonneg_left h₀ (pow_nonneg hp r))) real_inner_self_nonneg

end Dar.Boundary
