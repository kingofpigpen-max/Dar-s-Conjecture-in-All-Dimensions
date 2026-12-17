module

public import Dar.CouplingExtension
public import Dar.CouplingScore

@[expose] public section

/-!
# Envelopes of affine tests

On a sum component the two affine minorants have the same linear
part in the position. Adding their constant and normal terms therefore
gives a minorant evaluated directly at the sum of the positions.
-/

open MeasureTheory
open scoped RealInnerProductSpace CompactlySupported

namespace Dar.Coupling
open Competitor

abbrev Terms (X : Type) [TopologicalSpace X] := C(X,ℝ) × ℝ

variable {n : ℕ} {X : Type} [MetricSpace X] {φ : X → U n × E n}

noncomputable def affine (φ : X → U n × E n) (p : Terms X) (b : C(X,E n))
    (z : U n × E n) (i : X) :=
  p.1 i + p.2 * (1 - ⟪(φ i).1.val,z.1.val⟫) + ⟪b i,z.2⟫

theorem continuous_affine (hφ : Continuous φ) (p : Terms X) (b : C(X,E n)) :
    Continuous (Function.uncurry (affine φ p b)) := by
  unfold Function.uncurry affine
  fun_prop

theorem continuous_fiber (hφ : Continuous φ) (p : Terms X) (b : C(X,E n)) (z : U n × E n) :
    Continuous (affine φ p b z) :=
  (continuous_affine hφ p b).comp (continuous_const.prodMk continuous_id)

noncomputable def majorant (φ : X → U n × E n) (p : Terms X) (b : C(X,E n))
    (q : Terms X) (c : C(X,E n)) (z : U n × E n) :=
  envelope (affine φ p b z) (affine φ q c z)

private theorem affine_combo (p : Terms X) (b : C(X,E n)) (i : X) (u : U n) (x y : E n)
    {a d : ℝ} (he : a + d = 1) :
    affine φ p b (u,a • x + d • y) i =
      a * affine φ p b (u,x) i + d * affine φ p b (u,y) i := by
  simp only [affine,inner_add_right,real_inner_smul_right]
  linear_combination -(p.1 i + p.2 * (1 - ⟪(φ i).1.val,u.val⟫)) * he

variable [CompactSpace X] [Nonempty X]

theorem test_majorant (hφ : Continuous φ) (p : Terms X) (b : C(X,E n))
    (q : Terms X) (c : C(X,E n)) : Boundary.Test (majorant φ p b q c) := by
  refine ⟨continuous_envelope (continuous_affine hφ p b) (continuous_affine hφ q c),
    fun _ => envelope_nonneg _ _,fun u => ⟨convex_univ,?_⟩⟩
  intro x _ y _ a d ha hd he
  simp only [smul_eq_mul]
  refine envelope_le (add_nonneg (mul_nonneg ha (envelope_nonneg _ _))
    (mul_nonneg hd (envelope_nonneg _ _))) ?_ ?_
  · intro i
    rw [affine_combo p b i u x y he]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_envelope_left (continuous_fiber hφ p b _) _ i) ha)
      (mul_le_mul_of_nonneg_left (le_envelope_left (continuous_fiber hφ p b _) _ i) hd)
  · intro i
    rw [affine_combo q c i u x y he]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_envelope_right _ (continuous_fiber hφ q c _) i) ha)
      (mul_le_mul_of_nonneg_left (le_envelope_right _ (continuous_fiber hφ q c _) i) hd)

theorem compatible (hφ : Continuous φ) (k l d e : Terms X) (a b c : C(X,E n))
    (u : U n) (x y : E n) :
    majorant φ (d+e) c (d+e) c (u,x+y) ≤
      majorant φ k a d c (u,x) + majorant φ l b e c (u,y) := by
  have h (i : X) : affine φ (d+e) c (u,x+y) i ≤
      majorant φ k a d c (u,x) + majorant φ l b e c (u,y) := by
    have he : affine φ (d+e) c (u,x+y) i = affine φ d c (u,x) i + affine φ e c (u,y) i := by
      simp only [affine,Prod.fst_add,Prod.snd_add,ContinuousMap.add_apply,inner_add_right]
      ring
    rw [he]
    exact add_le_add (le_envelope_right _ (continuous_fiber hφ d c _) i)
      (le_envelope_right _ (continuous_fiber hφ e c _) i)
  exact envelope_le (add_nonneg (envelope_nonneg _ _) (envelope_nonneg _ _)) h h

omit [Nonempty X] in
theorem majorant_self (hφ : Continuous φ) (p : Terms X) (b : C(X,E n))
    (q : Terms X) (c : C(X,E n)) (i : X) :
    p.1 i + ⟪b i,(φ i).2⟫ ≤ majorant φ p b q c (φ i) := by
  have h := le_envelope_left (continuous_fiber hφ p b (φ i)) (affine φ q c (φ i)) i
  have hn := mem_sphere_zero_iff_norm.mp (φ i).1.property
  exact le_trans (le_of_eq (by simp [affine,hn])) h

end Dar.Coupling
