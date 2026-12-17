module

public import Dar.PositionTests
public import Dar.PositionFactors

@[expose] public section

/-!
# The moment inequality at a limiting position

Apply the common boundary estimate before passing to the limit.
Only the two summands require an upper bound on the affine test.
-/

open MeasureTheory Set Metric ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary
open Competitor Perturbed

variable {n : ℕ} {K L C : ConvexBody (E n)}

variable {w ε : ℝ} {K₀ L₀ : ConvexBody (E n)}

/-- The inequality obtained by testing with affine functions translated
to a common choice of origin. -/
def MomentBound (w ε : ℝ) (K₀ L₀ K L C : ConvexBody (E n)) (d : E n) (M : ℝ) : Prop :=
  ratio w ε K₀ L₀ K L * moment (Z ε (K+L)) d (2*M) +
    (2*w-1)*(v K*v L)^w * moment C d M ≤
    prefactor w ε K L / volume.real (K : Set (E n)) * moment K d M +
    prefactor w ε K L / volume.real (L : Set (E n)) * moment L d M

variable [NeZero n]

theorem RegularPair.moment_bound (P : RegularPair w ε K₀ L₀) (hn : 2 ≤ n)
    (hw : 1/2 < w) {x d : E n} {M : ℝ}
    (hk : ∀ y ∈ x +ᵥ P.K, 0 ≤ M + ⟪d,y⟫) (hl : ∀ y ∈ x +ᵥ P.L, 0 ≤ M + ⟪d,y⟫) :
    MomentBound w ε K₀ L₀ (x +ᵥ P.K) (x +ᵥ P.L) (x +ᵥ P.C) d M := by
  have h0 := P.contacts.inside
  rw [P.inter,interior_inter] at h0
  have hf := positive_test x d M
  have h := P.test _ _ _ hf hf (positive_test (x+x) d (2*M)) (positive_sum x d M)
  rw [integral_positive_part hn ⟨0,h0.1⟩ hk,integral_positive_part hn ⟨0,h0.2⟩ hl] at h
  have hi : (interior (Z ε (P.K+P.L) : Set (E n))).Nonempty :=
    ⟨0,interior_Z_sum h0.1 h0.2 ε⟩
  have hδ : 0 ≤ (2*w-1)*(v P.K*v P.L)^w :=
    mul_nonneg (by linarith) (Real.rpow_nonneg P.minimum.toNormalized.product_pos.le _)
  have hs := add_le_add
    (mul_le_mul_of_nonneg_left (positive_offset hn hi (x+x) d (2*M) (σ ε (P.K+P.L)))
      (P.minimum.ratio_pos (by omega)).le)
    (mul_le_mul_of_nonneg_left (positive_cost hn ⟨0,P.contacts.inside⟩ P.split x d M) hδ)
  have he := hs.trans h
  unfold MomentBound
  simpa only [ratio,prefactor,T_vadd,Selection.sum_translate,Z_vadd,coe_vadd,
    Measure.real,measure_vadd,v_vadd] using he

omit [NeZero n] in
private theorem common_constant {X : ℕ → ConvexBody (E n)}
    (ht : Tendsto X atTop (𝓝 K)) (d : E n) :
    ∃ M : ℝ, ∀ i, ∀ y ∈ X i, 0 ≤ M + ⟪d,y⟫ := by
  have hu := TopologicalSpace.NonemptyCompacts.isCompact_biUnion_coe_of_isCompact
    (ht.isCompact_insert_range.image ConvexBody.isometry_toNonemptyCompacts.continuous)
  obtain ⟨M,hM⟩ := hu.exists_bound_of_continuousOn
    (show Continuous (fun y : E n => ⟪d,y⟫) by fun_prop).continuousOn
  refine ⟨M,fun i y hy => ?_⟩
  have h := hM y (mem_biUnion (mem_image_of_mem _ (mem_insert_of_mem _ (mem_range_self i))) hy)
  rw [Real.norm_eq_abs] at h
  linarith [(abs_le.mp h).1]

omit [NeZero n] in
private theorem inter_shift (x : E n) (hi : (interior (K : Set (E n))).Nonempty) :
    (interior (↑(x +ᵥ K) : Set (E n))).Nonempty := by
  rw [coe_vadd,interior_vadd]
  exact hi.image _

theorem moment_bound_limit (hn : 2 ≤ n) (hw : 1/2 < w)
    (hk : (0 : E n) ∈ interior (K : Set (E n))) (hl : (0 : E n) ∈ interior (L : Set (E n)))
    (hc : (0 : E n) ∈ interior (C : Set (E n)))
    {e : ℕ → ℝ} (P : ∀ i, RegularPair w (e i) K L) (he : Tendsto e atTop (𝓝 0))
    (x : ℕ → E n) {a z : E n}
    (hx : Tendsto (fun i => x i +ᵥ (P i).K) atTop (𝓝 K))
    (hy : Tendsto (fun i => x i +ᵥ (P i).L) atTop (𝓝 (z +ᵥ L)))
    (hz : Tendsto (fun i => x i +ᵥ (P i).C) atTop (𝓝 (a +ᵥ C))) (d : E n) :
    ∃ M : ℝ, ratio w 0 K L K L * moment (z +ᵥ (K+L)) d (2*M) +
      (2*w-1)*(v K*v L)^w * moment (a +ᵥ C) d M ≤
      prefactor w 0 K L / volume.real (K : Set (E n)) * moment K d M +
      prefactor w 0 K L / volume.real (L : Set (E n)) * moment (z +ᵥ L) d M := by
  obtain ⟨A,hA⟩ := common_constant hx d
  obtain ⟨B,hB⟩ := common_constant hy d
  let M := max A B
  have hf := factor_limits hn hw ⟨0,hk⟩ ⟨0,hl⟩ hx hy he
  have h₁ := hf.ratio.mul
    (moment_limit hn (inter_shift z ⟨0,add_inside hk hl⟩) hf.sum d (2*M))
  have h₂ := hf.contact.mul (moment_limit hn (inter_shift a ⟨0,hc⟩) hz d M)
  have h₃ := hf.left.mul (moment_limit hn ⟨0,hk⟩ hx d M)
  have h₄ := hf.right.mul (moment_limit hn (inter_shift z ⟨0,hl⟩) hy d M)
  refine ⟨M,le_of_tendsto_of_tendsto' (h₁.add h₂) (h₃.add h₄) fun i => ?_⟩
  exact (P i).moment_bound hn hw (x := x i) (d := d) (M := M)
    (fun y hy' => (hA i y hy').trans (add_le_add (le_max_left _ _) le_rfl))
    (fun y hy' => (hB i y hy').trans (add_le_add (le_max_right _ _) le_rfl))

end Dar.Boundary
