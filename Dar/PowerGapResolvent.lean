module

public import Dar.RollingDet

@[expose] public section

/-!
# Resolvent comparison along a difference eigenvector

Write the resolvent as the maximum of a quadratic functional. Testing
the second maximum at a suitable multiple of the first maximizer
gives the desired gain without a formula for a rank-one inverse.
-/

open LinearMap
open scoped RealInnerProductSpace

namespace Dar.PowerGap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {A B : V →ₗ[ℝ] V}

noncomputable abbrev basis (hA : A.IsPositive) :=
  hA.isSymmetric.eigenvectorBasis (rfl : Module.finrank ℝ V = _)

noncomputable abbrev eig (hA : A.IsPositive) :=
  hA.isSymmetric.eigenvalues (rfl : Module.finrank ℝ V = _)

/-- The quadratic form of a scalar function of a positive operator. -/
noncomputable def eval (hA : A.IsPositive) (f : ℝ → ℝ) (x : V) :=
  ∑ i, ⟪x,basis hA i⟫^2 * f (eig hA i)

theorem eig_nonneg (hA : A.IsPositive) (i : Fin (Module.finrank ℝ V)) :
    0 ≤ eig hA i := hA.nonneg_eigenvalues rfl i

theorem eval_id (hA : A.IsPositive) (x : V) : eval hA id x = ⟪A x,x⟫ := by
  rw [← (basis hA).sum_inner_mul_inner (A x) x]
  apply Finset.sum_congr rfl
  intro i _
  have he : A (basis hA i) = eig hA i • basis hA i :=
    hA.isSymmetric.apply_eigenvectorBasis rfl i
  rw [hA.isSymmetric x (basis hA i),he,real_inner_smul_right,real_inner_comm x (basis hA i)]
  simp only [id_eq]
  ring

theorem eval_basis (hA : A.IsPositive) (f : ℝ → ℝ) (i : Fin (Module.finrank ℝ V)) :
    eval hA f (basis hA i) = f (eig hA i) := by
  unfold eval
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [(basis hA).inner_eq_zero hj.symm]
    simp
  · simp

noncomputable def resolvent (hA : A.IsPositive) (t : ℝ) (v : V) :=
  eval hA (fun a => (t+a)⁻¹) v

private noncomputable def Q (A : V →ₗ[ℝ] V) (t : ℝ) (x : V) := t*‖x‖^2 + ⟪A x,x⟫

omit [FiniteDimensional ℝ V] in
private theorem Q_smul (A : V →ₗ[ℝ] V) (t c : ℝ) (x : V) :
    Q A t (c • x) = c^2 * Q A t x := by
  unfold Q
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

private theorem Q_expansion (hA : A.IsPositive) (t : ℝ) (x : V) :
    Q A t x = ∑ i, ⟪x,basis hA i⟫^2 * (t + eig hA i) := by
  rw [Q,← (basis hA).sum_sq_inner_left x,← eval_id hA,eval,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [id_eq]
  ring

private theorem test (hA : A.IsPositive) {t : ℝ} (ht : 0 < t) (x v : V) :
    2 * ⟪x,v⟫ - Q A t x ≤ resolvent hA t v := by
  rw [← (basis hA).sum_inner_mul_inner x v,Q_expansion hA,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [real_inner_comm v (basis hA i),← div_eq_mul_inv]
  apply (le_div_iff₀ (add_pos_of_pos_of_nonneg ht (eig_nonneg hA i))).mpr
  linarith only [sq_nonneg (⟪x,basis hA i⟫ * (t+eig hA i) - ⟪v,basis hA i⟫)]

private theorem maximizer (hA : A.IsPositive) {t : ℝ} (ht : 0 < t) (v : V) :
    ∃ x, ⟪x,v⟫ = resolvent hA t v ∧ Q A t x = resolvent hA t v := by
  let e := basis hA
  let x := e.repr.symm (WithLp.toLp 2 (fun i => ⟪v,e i⟫ / (t+eig hA i)))
  have he (i) : ⟪x,e i⟫ = ⟪v,e i⟫ / (t+eig hA i) := by
    rw [real_inner_comm,← e.repr_apply_apply]
    simp [x]
  refine ⟨x,?_,?_⟩
  · rw [← e.sum_inner_mul_inner x v]
    apply Finset.sum_congr rfl
    intro i _
    rw [he,real_inner_comm v (e i)]
    change _ = ⟪v,e i⟫ ^ 2 * _
    ring
  · rw [Q_expansion hA]
    apply Finset.sum_congr rfl
    intro i _
    have hp := add_pos_of_pos_of_nonneg ht (eig_nonneg hA i)
    change ⟪x,e i⟫ ^ 2 * (t+eig hA i) = ⟪v,e i⟫ ^ 2 * _
    rw [he]
    field_simp

theorem resolvent_mono (hA : A.IsPositive) (hB : B.IsPositive)
    (hle : ∀ x, ⟪B x,x⟫ ≤ ⟪A x,x⟫) {t : ℝ} (ht : 0 < t) (v : V) :
    resolvent hA t v ≤ resolvent hB t v := by
  obtain ⟨x,hx,hq⟩ := maximizer hA ht v
  have hz : Q B t x ≤ Q A t x := add_le_add le_rfl (hle x)
  linarith only [hx,hq,hz,test hB ht x v]

private theorem gain_scalar {u d R S : ℝ} (hu : 0 < u) (hd : 0 ≤ d)
    (hl : (u+d)⁻¹ ≤ R) (ht : ∀ c : ℝ, 2*c*R - c^2*(R-d*R^2) ≤ S) :
    u⁻¹ - (u+d)⁻¹ ≤ S-R := by
  let c := (u+d)/u
  have h1 : 1 ≤ c := (one_le_div hu).mpr (le_add_of_nonneg_right hd)
  have h2 : u⁻¹ ≤ c * R := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (by linarith))
    unfold c
    exact le_of_eq (by field_simp)
  have h3 : d * c / (u+d) = c - 1 := by unfold c; field_simp; ring
  have h4 : d * c * R ≥ c - 1 := by
    rw [← h3,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hl (mul_nonneg hd (by linarith))
  have h5 : 0 ≤ c*R := (inv_pos.mpr hu).le.trans h2
  have h6 : (c-1) * R ≤ S-R := by
    linarith only [ht c,mul_le_mul_of_nonneg_right h4 h5]
  exact le_trans (by
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h1))
    unfold c
    exact le_of_eq (by field_simp)) h6

theorem resolvent_gain (hA : A.IsPositive) (hB : B.IsPositive)
    (hle : ∀ x, ⟪B x,x⟫ ≤ ⟪A x,x⟫) {d : ℝ} (hd : 0 ≤ d) {v : V} (hv : ‖v‖ = 1)
    (hev : (A-B) v = d • v) {t : ℝ} (ht : 0 < t) :
    (t + ⟪B v,v⟫)⁻¹ - (t + ⟪B v,v⟫ + d)⁻¹ ≤ resolvent hB t v - resolvent hA t v := by
  have h1 : ⟪v,v⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hv,one_pow]
  have h2 : A v = d • v + B v := sub_eq_iff_eq_add.mp hev
  have h3 (x : V) : Q B t x ≤ Q A t x - d*⟪x,v⟫^2 := by
    have h := hle (x - ⟪x,v⟫ • v)
    simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,h2,inner_add_left,h1] at h
    rw [hA.isSymmetric x v,hB.isSymmetric x v,h2,inner_add_right,real_inner_smul_right,
      real_inner_comm x v] at h
    unfold Q
    linarith only [h]
  have hu := add_pos_of_pos_of_nonneg ht (hB.inner_nonneg_left v)
  apply gain_scalar hu hd
  · have h := test hA ht ((t+⟪B v,v⟫+d)⁻¹ • v) v
    rw [real_inner_smul_left,h1,Q_smul,Q,hv,h2,inner_add_left,real_inner_smul_left,h1] at h
    apply le_trans _ h
    have hp := add_pos_of_pos_of_nonneg hu hd
    exact le_of_eq (by field_simp; ring)
  · intro c
    obtain ⟨x,hx,hq⟩ := maximizer hA ht v
    have h := test hB ht (c • x) v
    rw [Q_smul,real_inner_smul_left] at h
    linarith only [h,mul_le_mul_of_nonneg_left (h3 x) (sq_nonneg c),
      congrArg (fun a => c^2*a) hq,congrArg (fun a => 2*c*a) hx,
      congrArg (fun a => c^2*d*a^2) hx]

end Dar.PowerGap
