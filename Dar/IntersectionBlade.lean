module

public import Dar.WedgeOrder
public import Dar.IntersectionDifferential

@[expose] public section

/-!
# The pullback estimate in exterior degree k

The vector inequality compares a Gram operator with the derivative
of the normal. Exterior powers preserve this order. The displacement
ratio in the resulting estimate cancels against the support gaps.
-/

open LinearMap exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Boundary.Intersection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {k : ℕ}

omit [FiniteDimensional ℝ V] in
theorem map_scale (A : V →ₗ[ℝ] V) (d : ℝ) (z : ⋀[ℝ]^k V) :
    exteriorPower.map k (d • A) z = d^k • exteriorPower.map k A z := by
  have hz : z ∈ Submodule.span ℝ (Set.range (ιMulti ℝ k (M := V))) := by simp [ιMulti_span]
  induction hz using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,smul_add]
  | smul a x _ hx => rw [map_smul,map_smul,hx,smul_comm a]
  | mem x hx =>
    obtain ⟨v,rfl⟩ := hx
    rw [map_apply_ιMulti,map_apply_ιMulti]
    simp only [Function.comp_def,LinearMap.smul_apply]
    rw [AlternatingMap.map_smul_univ _ (fun _ => d)]
    simp

theorem blade_bound {A T : V →ₗ[ℝ] V} {c : ℝ}
    (hA : A.IsPositive) (hc : 0 < c) (h : ∀ x, c*‖T x‖^2 ≤ 2*⟪A x,x⟫)
    (z : ⋀[ℝ]^k V) : ‖exteriorPower.map k T z‖^2 ≤
      (2/c)^k * ⟪exteriorPower.map k A z,z⟫ := by
  have hT : (adjoint T ∘ₗ LinearMap.id ∘ₗ T).IsPositive := isPositive_id.adjoint_conj T
  have hq (x y : V) : ⟪(adjoint T ∘ₗ LinearMap.id ∘ₗ T) x,y⟫ = ⟪(LinearMap.id (R:=ℝ)) (T x),T y⟫ :=
    adjoint_inner_left _ _ _
  have hl (x : V) : ⟪(adjoint T ∘ₗ LinearMap.id ∘ₗ T) x,x⟫ ≤ ⟪((2/c) • A) x,x⟫ := by
    rw [hq,LinearMap.id_apply,real_inner_self_eq_norm_sq,LinearMap.smul_apply,real_inner_smul_left,
      div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm]
    exact h x
  have he := Wedge.mono hT (hA.smul_of_nonneg (by positivity)) hl z
  rwa [Wedge.congruence T LinearMap.id hq,map_id,LinearMap.id_apply,real_inner_self_eq_norm_sq,
    map_scale,real_inner_smul_left] at he

theorem pullback_bound {A T : V →ₗ[ℝ] V} {t b f g : ℝ}
    (hA : A.IsPositive) (ht : 0 < t) (hb : 0 < b)
    (hf : 0 < f) (hfg : f ≤ b*g)
    (h : ∀ x, t*b*‖T x‖^2 ≤ 2*⟪A x,x⟫) (ω z : ⋀[ℝ]^k V) :
    f^(k+1) * ⟪ω,exteriorPower.map k T z⟫^2 ≤
      f * ((2/t)*g)^k * ‖ω‖^2 * ⟪exteriorPower.map k A z,z⟫ := by
  have hs : ⟪ω,exteriorPower.map k T z⟫^2 ≤ ‖ω‖^2 * ‖exteriorPower.map k T z‖^2 := by
    rw [← mul_pow]
    exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _))
  have hbnd := hs.trans (mul_le_mul_of_nonneg_left
    (blade_bound hA (mul_pos ht hb) h z) (sq_nonneg _))
  have he : f * (2/(t*b)) ≤ (2/t)*g := by
    calc
      _ ≤ (b*g) * (2/(t*b)) := mul_le_mul_of_nonneg_right hfg (by positivity)
      _ = _ := by field_simp
  have hn : 0 ≤ ⟪exteriorPower.map k A z,z⟫ := (Wedge.positive hA k).2 z
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hbnd (pow_nonneg hf.le (k+1))
    _ = f * (f * (2/(t*b)))^k * ‖ω‖^2 * ⟪exteriorPower.map k A z,z⟫ := by
      rw [mul_pow f,pow_succ]; ring
    _ ≤ _ := by gcongr

open Set ConvexBody Competitor
open scoped Pointwise

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β b f : ℝ} {x y o : E n} {u v : U n}

theorem Match.pullback [NeZero n] (m : Match K L C o β u v x y b)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (ht : 0 < t) (he : L = Y+t • unitBall n) (ho : o ∈ interior (C : Set (E n)))
    (hβ : 1 ≤ β) (hr : 0 < r) (hd : DifferentiableAt ℝ (transfer C Y t) (x+r • u.val))
    (hg : DifferentiableAt ℝ (gauss C) (x+r • u.val)) (hf : 0 < f)
    (hf' : f ≤ gap K C o β u) (ω z : ⋀[ℝ]^k (E n)) :
    f^(k+1) * ⟪ω,exteriorPower.map k (fderiv ℝ (transfer C Y t) (x+r • u.val)).toLinearMap z⟫^2 ≤
      f * ((2/t)*gap K C o β v)^k * ‖ω‖^2 *
        ⟪exteriorPower.map k (shape C (x+r • u.val)).toLinearMap z,z⟫ := by
  have hx : 0 < coreDist C (x+r • u.val) := by rwa [coreDist_ray m.first hr.le]
  exact pullback_bound (shape_positive hx hg).toLinearMap ht m.pos hf
    (hf'.trans (m.gap_le ho hβ)) (m.differential hi ht he ho hβ hr hd hg) ω z

end Dar.Boundary.Intersection
