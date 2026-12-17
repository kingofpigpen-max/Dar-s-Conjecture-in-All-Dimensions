module

public import Dar.FormCurvature

@[expose] public section

/-!
# The pointwise terms of the divergence identity

At a point take an orthonormal frame for the metric and write D and H
for the first and second covariant derivatives of a form. We compute
the four terms obtained by the product rule after the complementary
minor coefficients have dropped out of the divergence. This calculation
allows the form to have nonzero exterior derivative and codifferential.
-/

open TauCeti
open scoped RealInnerProductSpace

namespace Dar.Forms

noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype ι] {k : ℕ} (b : OrthonormalBasis ι ℝ V)

/-- Alternation of the covariant derivative. -/
def differential (D : ι → Form V k) : Form V (k+1) :=
  ∑ i, exterior (b i) (D i)

/-- Trace of the covariant derivative with the form index. -/
def cotrace (D : ι → Form V (k+1)) : Form V k :=
  ∑ i, (D i).curryLeft (b i)

/-- Squared Gram norm of a form. -/
def square (α : Form V k) : ℝ := alternatingFormInner V k α α

theorem square_nonneg (α : Form V k) : 0 ≤ square α := alternatingFormInner_self_nonneg α

theorem square_sum (F : ι → Form V k) :
    square (∑ i, F i) = ∑ i, ∑ j, alternatingFormInner V k (F i) (F j) := by
  simp only [square,map_sum,LinearMap.sum_apply]
  exact Finset.sum_comm

theorem crossed_terms (D : ι → Form V (k+1)) :
    ∑ i, ∑ j, alternatingFormInner V (k+2) (exterior (b i) (D j)) (exterior (b j) (D i)) =
      (∑ i, square (D i)) - square (cotrace b D) := by
  classical
  simp only [exterior_inner,Finset.sum_sub_distrib,orthonormal_iff_ite.mp b.orthonormal,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,cotrace,square_sum]
  congr 1
  exact Finset.sum_comm

/-- Component of the vector field whose divergence gives the
energy estimate. -/
def flux (α : Form V (k+1)) (D : ι → Form V (k+1)) (j : ι) : ℝ :=
  ∑ i, (alternatingFormInner V (k+2) (exterior (b i) α) (exterior (b j) (D i)) -
        alternatingFormInner V (k+2) (exterior (b i) (D i)) (exterior (b j) α))

/-- The product-rule terms in the divergence of the flux, with
H j i denoting the second covariant derivative in that order. -/
def divergenceTerms (α : Form V (k+1)) (D : ι → Form V (k+1))
    (H : ι → ι → Form V (k+1)) : ℝ :=
  ∑ i, ∑ j,
    (alternatingFormInner V (k+2) (exterior (b i) (D j)) (exterior (b j) (D i)) +
     alternatingFormInner V (k+2) (exterior (b i) α) (exterior (b j) (H j i)) -
     alternatingFormInner V (k+2) (exterior (b i) (D i)) (exterior (b j) (D j)) -
     alternatingFormInner V (k+2) (exterior (b i) (H j i)) (exterior (b j) α))

/-- The algebraic divergence identity, before integration over the
domain and without any harmonicity hypothesis. -/
theorem divergence_identity (c : ι → V) (hc : ∀ i j, ⟪b i,c j⟫ = ⟪b j,c i⟫)
    (α : Form V (k+1)) (D : ι → Form V (k+1)) (H : ι → ι → Form V (k+1))
    (hH : ∀ j i, H j i - H i j = curvature b c α j i) :
    divergenceTerms b α D H = (∑ i, square (D i)) - square (differential b D)
      - square (cotrace b D) + (k+1 : ℝ) * variation b c α := by
  have hs : (∑ i, ∑ j, alternatingFormInner V (k+2)
      (exterior (b i) (H j i)) (exterior (b j) α)) =
      ∑ i, ∑ j, alternatingFormInner V (k+2)
        (exterior (b i) α) (exterior (b j) (H i j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      alternatingFormInner_comm _ _
  rw [← curvature_identity b c hc α,differential,square_sum]
  simp only [divergenceTerms,← hH,map_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    hs,crossed_terms]
  ring

/-- The pointwise inequality to use with the divergence theorem. -/
theorem variation_le (c : ι → V) (hc : ∀ i j, ⟪b i,c j⟫ = ⟪b j,c i⟫)
    (α : Form V (k+1)) (D : ι → Form V (k+1)) (H : ι → ι → Form V (k+1))
    (hH : ∀ j i, H j i - H i j = curvature b c α j i) :
    (k+1 : ℝ) * variation b c α ≤
      divergenceTerms b α D H + square (differential b D) + square (cotrace b D) := by
  rw [divergence_identity b c hc α D H hH]
  linarith [show 0 ≤ ∑ i, square (D i) from Finset.sum_nonneg fun i _ => square_nonneg _]

/-- The outward flux when the form has zero normal contraction. -/
theorem flux_eq (α : Form V (k+1)) (D : ι → Form V (k+1)) (n : ι)
    (hn : α.curryLeft (b n) = 0) :
    flux b α D n =
      ∑ i, alternatingFormInner V k ((D i).curryLeft (b n)) (α.curryLeft (b i)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [exterior_inner,exterior_inner,hn,map_zero,LinearMap.zero_apply,
    alternatingFormInner_comm α (D i)]
  ring

private theorem gram_nonneg {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (Q : ι → ι → ℝ) (z : ι → W) (n : ι) (hz : z n = 0)
    (hq : ∀ v : ι → ℝ, v n = 0 → 0 ≤ ∑ i, ∑ j, Q i j * v j * v i) :
    0 ≤ ∑ i, ∑ j, Q i j * ⟪z j,z i⟫ := by
  let e := stdOrthonormalBasis ℝ W
  have h (i j : ι) :
      Q i j * ⟪z j,z i⟫ = ∑ p, Q i j * ⟪z j,e p⟫ * ⟪z i,e p⟫ := by
    rw [← e.sum_inner_mul_inner (z j) (z i),Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [real_inner_comm (z i) (e p),mul_assoc]
  simp_rw [h]
  conv_rhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun p _ => hq (fun i => ⟪z i,e p⟫) (by simp [hz])

/-- With tangential boundary values, nonnegativity of the symmetric
part of the tangential shape operator suffices for the flux sign.
The row corresponding to the normal direction is immaterial. -/
theorem flux_nonpos (α : Form V (k+1)) (D : ι → Form V (k+1)) (n : ι)
    (hn : α.curryLeft (b n) = 0) (A : ι → V)
    (ht : ∀ i, i ≠ n → (D i).curryLeft (b n) = -α.curryLeft (A i))
    (hq : ∀ v : ι → ℝ, v n = 0 → 0 ≤ ∑ i, ∑ j, ⟪b j,A i⟫ * v j * v i) :
    flux b α D n ≤ 0 := by
  let T (u : V) := (alternatingFormEquiv V k).symm (α.curryLeft u)
  have hT : T (b n) = 0 := by simp [T,hn]
  have he (i : ι) :
      alternatingFormInner V k ((D i).curryLeft (b n)) (α.curryLeft (b i)) =
        -(∑ j, ⟪b j,A i⟫ * ⟪T (b j),T (b i)⟫) := by
    by_cases hi : i = n
    · subst i
      simp [hn,hT]
    rw [ht i hi,alternatingFormInner_apply,map_neg,inner_neg_left]
    have hA : T (A i) = ∑ j, ⟪b j,A i⟫ • T (b j) := by
      nth_rw 1 [← b.sum_repr' (A i)]
      simp only [T,map_sum,map_smul]
    change -⟪T (A i),T (b i)⟫ = _
    rw [hA,sum_inner]
    simp only [real_inner_smul_left]
  rw [flux_eq b α D n hn]
  simp only [he,Finset.sum_neg_distrib,neg_nonpos]
  exact gram_nonneg (fun i j => ⟪b j,A i⟫) (fun i => T (b i)) n hT hq

end

end Dar.Forms
