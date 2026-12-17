module

public import Dar.BoundaryPositions
public import Dar.BoundaryLocal

@[expose] public section

/-!
# The cost of translating a lifted measure

The feasible positions form a compact convex set. Since each lifted
measure is supported on the product of the sphere and a fixed body,
the translated costs are continuous and convex on the entire space.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise

namespace Dar.Boundary
open Competitor

variable {n : ℕ} {K L C : ConvexBody (E n)} {F G : U n × E n → ℝ}

theorem positions_zero (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L) :
    (0 : E n × E n) ∈ positions K L C := by
  intro x hx
  have h : x ∈ (K : Set (E n)) ∩ L := hi ▸ (show x ∈ (C : Set _) from hx)
  simpa using h

theorem positions_compact (K L : ConvexBody (E n)) (hC : (0 : E n) ∈ C) :
    IsCompact (positions K L C) := by
  apply (K.isCompact.prod L.isCompact).of_isClosed_subset
  · simp only [positions,ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    exact (K.isClosed.preimage (continuous_const.add continuous_fst)).inter
      (L.isClosed.preimage (continuous_const.add continuous_snd))
  · intro p hp
    simpa using hp 0 hC

theorem positions_convex (K L C : ConvexBody (E n)) : Convex ℝ (positions K L C) := by
  intro p hp q hq a b ha hb hab x hx
  have he (y z : E n) : x + (a • y + b • z) = a • (x+y) + b • (x+z) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]
  change x + (a • p.1 + b • q.1) ∈ K ∧ x + (a • p.2 + b • q.2) ∈ L
  rw [he,he]
  exact ⟨K.convex (hp x hx).1 (hq x hx).1 ha hb hab,L.convex (hp x hx).2 (hq x hx).2 ha hb hab⟩

variable [NeZero n] {μ ν : Measure (U n × E n)}

private theorem restrict_joint (hn : 2 ≤ n) (hC : (interior (C : Set (E n))).Nonempty)
    (hm : μ ≤ joint C) :
    μ.restrict (univ ×ˢ (C : Set (E n))) = μ := by
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [(ae_mono hm) (joint_mem hn hC)] with z hz
  exact ⟨mem_univ _,hz⟩

theorem integrable_joint (hn : 2 ≤ n) (hC : (interior (C : Set (E n))).Nonempty)
    (hm : μ ≤ joint C) (hf : Continuous F) : Integrable F μ := by
  have := joint_finite hn hC
  have := isFiniteMeasure_of_le _ hm
  rw [← restrict_joint hn hC hm]
  exact hf.continuousOn.integrableOn_compact (isCompact_univ.prod C.isCompact)

private theorem continuous_shift (hn : 2 ≤ n) (hC : (interior (C : Set (E n))).Nonempty)
    (hm : μ ≤ joint C) (hf : Continuous F) :
    Continuous (fun x : E n => ∫ z, F (z.1,z.2+x) ∂μ) := by
  have := joint_finite hn hC
  have := isFiniteMeasure_of_le _ hm
  rw [← restrict_joint hn hC hm]
  exact continuous_parametric_integral_of_continuous
    (f := fun x : E n => fun z : U n × E n => F (z.1,z.2+x))
    (by unfold Function.uncurry; fun_prop) (isCompact_univ.prod C.isCompact)

theorem continuous_cost (hn : 2 ≤ n) (hC : (interior (C : Set (E n))).Nonempty)
    (hj : joint C = μ + ν) (hf : Continuous F) (hg : Continuous G) :
    Continuous (cost μ ν F G) :=
  ((continuous_shift hn hC ((Measure.le_add_right le_rfl).trans_eq hj.symm) hf).comp
    continuous_fst).add ((continuous_shift hn hC ((Measure.le_add_left le_rfl).trans_eq hj.symm)
      hg).comp continuous_snd)

private theorem shifted_convex (hn : 2 ≤ n) (hC : (interior (C : Set (E n))).Nonempty)
    (hm : μ ≤ joint C) (hf : Test F) {x y : E n} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (∫ z, F (z.1,z.2+(a • x + b • y)) ∂μ) ≤
      a * (∫ z, F (z.1,z.2+x) ∂μ) + b * (∫ z, F (z.1,z.2+y) ∂μ) := by
  have hc := hf.cont
  have hi (w : E n) : Integrable (fun z => F (z.1,z.2+w)) μ :=
    integrable_joint hn hC hm (by fun_prop)
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((hi x).const_mul a) ((hi y).const_mul b)]
  apply integral_mono (hi _) (((hi x).const_mul a).add ((hi y).const_mul b))
  intro z
  have h := (hf.convex z.1).2 (mem_univ (z.2+x)) (mem_univ (z.2+y)) ha hb hab
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul] at h
  exact h

theorem convex_cost (hn : 2 ≤ n) (hC : (interior (C : Set (E n))).Nonempty)
    (hj : joint C = μ + ν) (hF : Test F) (hG : Test G) :
    ConvexOn ℝ univ (cost μ ν F G) := by
  refine ⟨convex_univ,?_⟩
  intro p _ q _ a b ha hb hab
  have h1 := shifted_convex hn hC ((Measure.le_add_right le_rfl).trans_eq hj.symm)
    hF (x := p.1) (y := q.1) ha hb hab
  have h2 := shifted_convex hn hC ((Measure.le_add_left le_rfl).trans_eq hj.symm)
    hG (x := p.2) (y := q.2) ha hb hab
  simp only [cost, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,smul_eq_mul]
  linarith only [h1,h2]

end Dar.Boundary
