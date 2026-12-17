module

public import Dar.PrekopaWedge

@[expose] public section

/-!
# Concave scalar potentials

Concavity gives a nonpositive Hessian on every line. Pairing it
with the Gram matrix of a positive operator preserves that sign
after contraction. This is the correction term for multiplication
of a matrix weight by the exponential of the potential.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Dar.Prekopa

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {O : Set X} {q : X → ℝ} {x : X}

theorem scalar_line (x d : X) (t : ℝ) (h : ContDiffAt ℝ 2 q (x + t • d)) :
    HasDerivAt (fun s : ℝ => q (x+s • d)) (fderiv ℝ q (x+t • d) d) t :=
  (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ (line_deriv x d t)

theorem scalar_line2 (x d e : X) (t : ℝ) (h : ContDiffAt ℝ 2 q (x + t • d)) :
    HasDerivAt (fun s : ℝ => fderiv ℝ q (x+s • d) e)
      (fderiv ℝ (fderiv ℝ q) (x+t • d) d e) t := by
  have hh : ContDiffAt ℝ 1 (fderiv ℝ q) (x+t • d) := h.fderiv_right (by norm_num)
  have hd := (hh.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (line_deriv x d t)
  simpa only [Function.comp_def,map_zero,add_zero] using hd.clm_apply (hasDerivAt_const t e)

private theorem scalar_jet (ho : IsOpen O) (hq : ContDiffOn ℝ 2 q O)
    (hx : x ∈ O) (d : X) :
    Jet (fun t : ℝ => q (x+t • d)) 0 (fderiv ℝ q x d) (fderiv ℝ (fderiv ℝ q) x d d) := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, x+t • d ∈ O :=
    (show Continuous (fun t : ℝ => x+t • d) from by fun_prop).continuousAt.preimage_mem_nhds
      (ho.mem_nhds (by simpa using hx))
  have h (t : ℝ) (ht : x+t • d ∈ O) := hq.contDiffAt (ho.mem_nhds ht)
  exact ⟨fun s => fderiv ℝ q (x+s • d) d,he.mono (fun t ht => scalar_line _ _ _ (h t ht)),
    by simp,by simpa using scalar_line2 x d d 0 (h 0 he.self_of_nhds)⟩

theorem hessian_nonpos (ho : IsOpen O) (hq : ContDiffOn ℝ 2 q O)
    (hc : ConcaveOn ℝ O q) (hx : x ∈ O) (d : X) :
    fderiv ℝ (fderiv ℝ q) x d d ≤ 0 := by
  have hm := ((scalar_jet ho hq hx d).add (scalar_jet ho hq hx (-d))).const_mul (-1)
  have he (e : X) : ∀ᶠ t : ℝ in 𝓝 0, x+t • e ∈ O :=
    (show Continuous (fun t : ℝ => x+t • e) from by fun_prop).continuousAt.preimage_mem_nhds
      (ho.mem_nhds (by simpa using hx))
  have hb : IsLocalMin (fun t : ℝ => -1 * (q (x+t • d) + q (x+t • (-d)))) 0 := by
    filter_upwards [he d,he (-d)] with t ht ht'
    have hh := hc.2 ht ht' (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    have ha : (1/2:ℝ) • (x+t • d) + (1/2:ℝ) • (x+t • (-d)) = x := by
      rw [← smul_add,smul_neg]
      module
    rw [ha,smul_eq_mul,smul_eq_mul] at hh
    simp only [zero_smul,add_zero]
    linarith
  have hh := hm.nonneg hb
  simp only [map_neg,neg_apply,neg_neg] at hh
  linarith

variable [FiniteDimensional ℝ V] {A : Operator V} {D : First X V} {H : Second X V}

private theorem hessian_contraction (ha : A.IsPositive) {B : X →L[ℝ] X →L[ℝ] ℝ}
    (hb : ∀ d, B d d ≤ 0) {m : ℕ} (d : Fin m → X) (v : Fin m → V) :
    (∑ i, ∑ j, B (d i) (d j)*⟪A (v j),v i⟫) ≤ 0 := by
  obtain ⟨S,hS⟩ := factor ha
  let e := stdOrthonormalBasis ℝ V
  let r (l) (i) := ⟪S (v i),e l⟫
  have he (i j) : ⟪A (v j),v i⟫ = ∑ l, r l j * r l i := by
    rw [hS,← e.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro l _
    rw [real_inner_comm (S (v i)) (e l)]
  have h (l) : (∑ i, ∑ j, B (d i) (d j)*(r l j*r l i)) ≤ 0 := by
    refine le_trans (le_of_eq ?_) (hb (∑ i, r l i • d i))
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he,Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (Finset.sum_nonpos (s := Finset.univ) (fun l _ => h l))
  rw [Finset.sum_comm (f := fun l i => ∑ j, B (d i) (d j)*(r l j*r l i))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem Nakano.scalar (h : Nakano A D H) (r : X → ℝ) {s : ℝ} (hs : 0 < s)
    {B : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ d, B d d ≤ 0) (hsym : ∀ d e, B d e = B e d) :
    Nakano (s • A) (mulFirst A D r s s)
      (fun d e => mulSecond A D H r s s s d e + (s*B d e) • A) := by
  have hh := h.multiply r hs (show s*s ≤ s^2 by rw [sq])
  refine ⟨hh.positive,hh.definite,hh.symm,?_,?_⟩
  · intro d e x y
    have he : ⟪A x,y⟫ = ⟪A y,x⟫ := (h.positive.isSymmetric x y).trans (real_inner_comm _ _)
    simp only [add_apply,smul_apply,inner_add_left,real_inner_smul_left]
    rw [hh.flip d e x y,he,hsym d e]
  · intro m d v z hz
    simp only [add_apply,smul_apply,inner_add_left,real_inner_smul_left,Finset.sum_add_distrib]
    refine add_le_of_le_of_nonpos (by simpa only [smul_apply,real_inner_smul_left] using hh.bound m d v z hz) ?_
    simp_rw [mul_assoc,← Finset.mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos hs.le (hessian_contraction h.positive hb d v)

end Dar.Prekopa
