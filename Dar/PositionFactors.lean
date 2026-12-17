module

public import Dar.PerturbedFactor
public import Dar.SelectionMatrix

@[expose] public section

/-!
# Coefficients at a limiting maximum position

The second body may converge to a translate of the reference body.
This translation persists in the regularized sum and drops out of
all scalar coefficients. At zero perturbation the constant terms
are precisely the two Euler identities evaluated at one.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped Pointwise

namespace Dar.Boundary
open Competitor Perturbed

variable {n : ℕ} {K L C : ConvexBody (E n)} {P : Bodies n} {w : ℝ}
  {X Y : ℕ → ConvexBody (E n)} {ε : ℕ → ℝ} {z : E n}

/-- The four scalar coefficients, the parallel radius, and the
regularized sum along a sequence of positions. -/
structure FactorLimits (w : ℝ) (K L : ConvexBody (E n)) (z : E n)
    (X Y : ℕ → ConvexBody (E n)) (ε : ℕ → ℝ) : Prop where
  left : Tendsto (fun i => prefactor w (ε i) (X i) (Y i) / volume.real (X i : Set (E n)))
    atTop (𝓝 (prefactor w 0 K L / volume.real (K : Set (E n))))
  right : Tendsto (fun i => prefactor w (ε i) (X i) (Y i) / volume.real (Y i : Set (E n)))
    atTop (𝓝 (prefactor w 0 K L / volume.real (L : Set (E n))))
  ratio : Tendsto (fun i => Perturbed.ratio w (ε i) K L (X i) (Y i))
    atTop (𝓝 (Perturbed.ratio w 0 K L K L))
  contact : Tendsto (fun i => (2*w-1)*(v (X i)*v (Y i))^w)
    atTop (𝓝 ((2*w-1)*(v K*v L)^w))
  offset : Tendsto (fun i => σ (ε i) (X i+Y i)) atTop (𝓝 0)
  sum : Tendsto (fun i => Z (ε i) (X i+Y i)) atTop (𝓝 (z +ᵥ (K+L)))

theorem factor_limits (hn : 2 ≤ n) (hw : 1/2 < w)
    (hK : (interior (K : Set (E n))).Nonempty)
    (hL : (interior (L : Set (E n))).Nonempty)
    (hx : Tendsto X atTop (𝓝 K)) (hy : Tendsto Y atTop (𝓝 (z +ᵥ L)))
    (he : Tendsto ε atTop (𝓝 0)) : FactorLimits w K L z X Y ε := by
  have hn' : 0 < n := by omega
  have hw' : 0 ≤ w := by linarith
  have hk := (pow_pos (v_pos hK) n).trans_eq (v_pow hn' _)
  have hl := (pow_pos (v_pos hL) n).trans_eq (v_pow hn' _)
  have hi : (interior (↑(K+L) : Set (E n))).Nonempty := by
    rw [coe_add]
    exact (hK.add hL).mono (interior_maximal (add_subset_add interior_subset interior_subset)
      isOpen_interior.add_right)
  have hs := (pow_pos (v_pos hi) n).trans_eq (v_pow hn' _)
  have hxy : K + (z +ᵥ L) = z +ᵥ (K+L) := by
    simpa using Selection.sum_translate 0 z K L
  have hv : Tendsto (fun i => v (X i)*v (Y i)) atTop (𝓝 (v K*v L)) := by
    simpa only [Function.comp_apply,v_vadd] using
      ((continuous_v.tendsto _).comp hx).mul ((continuous_v.tendsto _).comp hy)
  have hwv := hv.rpow_const (Or.inr hw')
  have hf : Tendsto (fun i => prefactor w (ε i) (X i) (Y i)) atTop
      (𝓝 (prefactor w 0 K L)) := (hwv.const_mul w).add (he.mul hv.sqrt)
  have hvx := (continuous_volume_real.tendsto _).comp hx
  have hvy : Tendsto (fun i => volume.real (Y i : Set (E n))) atTop
      (𝓝 (volume.real (L : Set (E n)))) := by
    simpa only [Function.comp_def,coe_vadd,Measure.real,measure_vadd] using
      (continuous_volume_real.tendsto _).comp hy
  have hz : Tendsto (fun i => Z (ε i) (X i+Y i)) atTop (𝓝 (z +ᵥ (K+L))) := by
    simpa only [Function.comp_def,Z_zero,hxy] using
      (continuous_Z.tendsto _).comp (he.prodMk_nhds (hx.add hy))
  have hzv : Tendsto (fun i => volume.real (Z (ε i) (X i+Y i) : Set (E n))) atTop
      (𝓝 (volume.real (↑(K+L) : Set (E n)))) := by
    simpa only [Function.comp_def,coe_vadd,Measure.real,measure_vadd] using
      (continuous_volume_real.tendsto _).comp hz
  have ht : Tendsto (fun i => T w (ε i) K L (X i) (Y i) 1) atTop
      (𝓝 (T w 0 K L K L 1)) := by
    simpa only [Function.comp_def,T,zero_mul,sub_zero,v_vadd] using
      ((continuous_T hw' K L).tendsto _).comp (hx.prodMk_nhds (hy.prodMk_nhds he))
  refine ⟨hf.div hvx hk.ne',hf.div hvy hl.ne',?_,hwv.const_mul _,?_,hz⟩
  · unfold Perturbed.ratio
    rw [Z_zero]
    exact ht.div hzv hs.ne'
  · simpa only [σ,Function.comp_apply,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using
      (he.pow 2).mul ((continuous_width.tendsto _).comp (hx.add hy))

theorem factor_limits_zero (hn : 2 ≤ n) (hw : 1/2 < w)
    (hK : (interior (K : Set (E n))).Nonempty)
    (hL : (interior (L : Set (E n))).Nonempty)
    (hx : Tendsto X atTop (𝓝 K)) (hy : Tendsto Y atTop (𝓝 L))
    (he : Tendsto ε atTop (𝓝 0)) : FactorLimits w K L 0 X Y ε :=
  factor_limits hn hw hK hL hx (by simpa using hy) he

private theorem rescale {a b t p q m : ℝ}
    (he : p / (a/w) - (2*w-1)*m = q / b) :
    w*t/a*p = t/b*q + (2*w-1)*t*m := by
  rw [div_div_eq_mul_div,div_eq_mul_inv,div_eq_mul_inv] at he
  simp only [div_eq_mul_inv]
  linarith only [congrArg (fun x => x*t) he]

theorem mass_identities {μ ν : Measure (U n)} (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (pos : Position P K L C) (hp : (model.data w).Minimizer w n P)
    (hc : Contacts K L C μ ν) :
    prefactor w 0 K L / volume.real (K : Set (E n)) * (areaMeasure (n-1) K).real univ =
      ratio w 0 K L K L * (areaMeasure (n-1) (K+L)).real univ +
        (2*w-1)*(v K*v L)^w * μ.real univ ∧
    prefactor w 0 K L / volume.real (L : Set (E n)) * (areaMeasure (n-1) L).real univ =
      ratio w 0 K L K L * (areaMeasure (n-1) (K+L)).real univ +
        (2*w-1)*(v K*v L)^w * ν.real univ := by
  have he := pos.euler_continuous (by omega) hw hw' hp hc (f := fun _ => 1) continuous_const
  simp only [integral_const,smul_eq_mul,mul_one] at he
  simp only [prefactor,ratio,Z_zero,T,zero_mul,add_zero,sub_zero,Real.one_rpow,mul_one]
  exact ⟨rescale he.1,rescale he.2⟩

end Dar.Boundary
