module

public import Dar.SmoothOrder
public import Dar.EllipsoidMixed
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

/-!
# Compactness and localization for curvature tests

For a fixed positive radius all normal and shape pairs lie, almost
everywhere, in the same compact set. Exact representations of a test
on individual normal fibers therefore yield uniform approximations by
finite sums with continuous coefficients on the sphere.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary.ShapeTests
open Competitor

abbrev Data (n : ℕ) := U n × (E n →L[ℝ] E n)

variable {n : ℕ} {K Y : ConvexBody (E n)} {s : ℝ}

def allowed (n : ℕ) (s : ℝ) : Set (Data n) :=
  {p | ‖p.2‖ ≤ s⁻¹ ∧ p.2.IsPositive ∧ p.2 p.1.val = 0}

theorem compact_allowed (n : ℕ) (s : ℝ) : IsCompact (allowed n s) := by
  have hc : IsClosed {A : E n →L[ℝ] E n | A.IsPositive} := by
    have he : {A : E n →L[ℝ] E n | A.IsPositive} =
        (⋂ v : E n, ⋂ w : E n, {A : E n →L[ℝ] E n | ⟪A v,w⟫ = ⟪v,A w⟫}) ∩
          ⋂ v : E n, {A : E n →L[ℝ] E n | 0 ≤ ⟪A v,v⟫} := by
      ext A
      simp only [mem_ofPred_eq,ContinuousLinearMap.isPositive_iff,mem_inter_iff,mem_iInter]
      rfl
    rw [he]
    exact (isClosed_iInter fun v => isClosed_iInter fun w =>
      isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop))
  have ht : IsClosed {p : Data n | p.2 p.1.val = 0} := isClosed_eq (by fun_prop) continuous_const
  have hb := (isCompact_univ (X := U n)).prod (isCompact_closedBall (0 : E n →L[ℝ] E n) s⁻¹)
  have h := hb.inter_right ((hc.preimage continuous_snd).inter ht)
  convert h using 1
  ext p
  simp only [allowed,mem_prod,mem_inter_iff,mem_univ,true_and,
    Metric.mem_closedBall,dist_zero_right,mem_preimage,mem_ofPred_eq]

private theorem uniform_at_fiber {G H : Data n → ℝ} (hG : Continuous G)
    (hH : Continuous H) {u : U n}
    (he : ∀ A, (u,A) ∈ allowed n s → H (u,A) = G (u,A))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ O : Set (U n), IsOpen O ∧ u ∈ O ∧
      ∀ p ∈ allowed n s, p.1 ∈ O → ‖H p-G p‖ ≤ δ := by
  let bad := allowed n s ∩ {p | δ ≤ ‖H p-G p‖}
  have h : IsCompact bad :=
    (compact_allowed n s).inter_right (isClosed_le continuous_const (hH.sub hG).norm)
  refine ⟨(Prod.fst '' bad)ᶜ,(h.image continuous_fst).isClosed.isOpen_compl,?_,?_⟩
  · rintro ⟨⟨v,A⟩,⟨ha,hb⟩,rfl⟩
    change δ ≤ ‖H (v,A)-G (v,A)‖ at hb
    rw [he _ ha,sub_self,norm_zero] at hb
    exact hδ.not_ge hb
  · exact fun p hp h' => le_of_not_gt fun h => h' ⟨p,⟨hp,h.le⟩,rfl⟩

/-- Closure under finite sums and multiplication by continuous weights
allows exact representations on each fiber to be patched together. -/
theorem local_approximation {Q : (Data n → ℝ) → Prop}
    (hcont : ∀ G, Q G → Continuous G)
    (hsum : ∀ {I : Type} [Fintype I] (H : I → Data n → ℝ)
      (w : I → U n → ℝ), (∀ i, Q (H i)) → (∀ i, Continuous (w i)) →
      Q (fun p => ∑ i, H i p * w i p.1))
    {G : Data n → ℝ} (hG : Continuous G)
    (hl : ∀ u : U n, ∃ H, Q H ∧ ∀ A, (u,A) ∈ allowed n s → H (u,A) = G (u,A))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ H, Q H ∧ ∀ p ∈ allowed n s, ‖H p-G p‖ ≤ δ := by
  classical
  choose H hH he using hl
  choose O ho hm he' using fun u => uniform_at_fiber hG (hcont _ (hH u)) (he u) hδ
  obtain ⟨I,hI⟩ := (isCompact_univ (X := U n)).elim_finite_subcover O ho
    (fun u _ => mem_iUnion.mpr ⟨u,hm u⟩)
  have hs : (univ : Set (U n)) ⊆ ⋃ i : I, O i.val := by
    intro u hu
    obtain ⟨i,h⟩ := mem_iUnion.mp (hI hu)
    obtain ⟨hi,hu'⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hu'⟩
  obtain ⟨w,hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : I => O i.val) (fun i => ho _) hs
  refine ⟨_,hsum (fun i : I => H i.val) (fun i => w i) (fun _ => hH _) (fun i => (w i).continuous),
    fun p hp => ?_⟩
  have hw₁ : ∑ i, w i p.1 = 1 := w.sum_finsupport' (mem_univ _) (Finset.subset_univ _)
  have heq : (∑ i : I, H i.val p * w i p.1) - G p =
      ∑ i : I, (H i.val p - G p) * w i p.1 := by
    simp only [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,hw₁,mul_one]
  rw [heq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, δ * w i p.1 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Real.norm_of_nonneg (w.nonneg i p.1)]
      by_cases h : w i p.1 = 0
      · rw [h,mul_zero,mul_zero]
      have h' : p.1 ∈ O i.val := hw i (subset_tsupport (w i) h)
      exact mul_le_mul_of_nonneg_right (he' i.val p hp h') (w.nonneg _ _)
    _ = δ := by rw [←Finset.mul_sum,hw₁,mul_one]

end Dar.Boundary.ShapeTests
