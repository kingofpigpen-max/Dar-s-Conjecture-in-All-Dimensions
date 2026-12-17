module

public import Dar.CouplingTests
public import Dar.CouplingMoments

@[expose] public section

/-!
# The linear constraint and its bound

A parameter consists of the two independent contact tests, the two
constant and normal terms on the sum, and a single vector field on
the sum. The prescribed evaluation uses only the source measures.
-/

open MeasureTheory
open scoped RealInnerProductSpace CompactlySupported

namespace Dar.Coupling
open Competitor

variable {n : ℕ} {X : Type} [MetricSpace X] [CompactSpace X] {φ : X → U n × E n}

abbrev Expr (X : Type) [TopologicalSpace X] (n : ℕ) := Terms X × C(X,E n)

abbrev Parameters (X : Type) [TopologicalSpace X] (n : ℕ) :=
  Expr X n × Expr X n × Terms X × Terms X × C(X,E n)

private noncomputable def edge (hφ : Continuous φ) :
    Expr X n →ₗ[ℝ] C_c(X × X,ℝ) where
  toFun p := pack (score φ p.1.1 p.1.2 p.2) (by unfold score; fun_prop)
  map_add' p q := by
    ext z
    change score φ (p.1.1+q.1.1) (p.1.2+q.1.2) (p.2+q.2) z =
      score φ p.1.1 p.1.2 p.2 z + score φ q.1.1 q.1.2 q.2 z
    simp only [score,ContinuousMap.add_apply,inner_add_left]
    ring
  map_smul' c p := by
    ext z
    change score φ (c • p.1.1) (c*p.1.2) (c • p.2) z = c * score φ p.1.1 p.1.2 p.2 z
    simp only [score,ContinuousMap.smul_apply,real_inner_smul_left,smul_eq_mul]
    ring

private noncomputable def node (hφ : Continuous φ) :
    Expr X n →ₗ[ℝ] C_c(X,ℝ) where
  toFun p := pack (fun i => p.1.1 i + ⟪p.2 i,(φ i).2⟫) (by fun_prop)
  map_add' p q := by
    ext i
    change (p.1.1 i + q.1.1 i) + ⟪p.2 i + q.2 i,(φ i).2⟫ =
      p.1.1 i + ⟪p.2 i,(φ i).2⟫ + (q.1.1 i + ⟪q.2 i,(φ i).2⟫)
    rw [inner_add_left]
    ring
  map_smul' c p := by
    ext i
    change c * p.1.1 i + ⟪c • p.2 i,(φ i).2⟫ = c * (p.1.1 i + ⟪p.2 i,(φ i).2⟫)
    rw [real_inner_smul_left,mul_add]

private noncomputable def edges (hφ : Continuous φ) :
    Parameters X n →ₗ[ℝ] Pair X × Pair X where
  toFun p := ((edge hφ p.1,edge hφ (p.2.2.1,p.2.2.2.2)),
    (edge hφ p.2.1,edge hφ (p.2.2.2.1,p.2.2.2.2)))
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    rw [← Prod.mk_add_mk, ← Prod.mk_add_mk,map_add,map_add]
    rfl
  map_smul' c p := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply]
    rw [← Prod.smul_mk, ← Prod.smul_mk,map_smul,map_smul]
    rfl

private noncomputable def merge : Parameters X n →ₗ[ℝ] Expr X n where
  toFun p := (p.2.2.1+p.2.2.2.1,p.2.2.2.2)
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk]
    rw [add_add_add_comm]
  map_smul' c p := by
    simp only [Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,RingHom.id_apply,smul_add]

variable [MeasurableSpace X] [BorelSpace X] {ΛK ΛL ΛD τK τL : Measure X}
  [IsFiniteMeasure ΛK] [IsFiniteMeasure ΛL] [IsFiniteMeasure ΛD]
  [IsFiniteMeasure τK] [IsFiniteMeasure τL]

private noncomputable def evaluation (ΛK ΛL ΛD : Measure X)
    [IsFiniteMeasure ΛK] [IsFiniteMeasure ΛL] [IsFiniteMeasure ΛD] (hφ : Continuous φ) :
    Parameters X n →ₗ[ℝ] ℝ :=
  (total ΛK).comp ((node hφ).comp (LinearMap.fst ℝ _ _)) +
  (total ΛL).comp ((node hφ).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))) +
  (total ΛD).comp ((node hφ).comp merge)

variable [Nonempty X]

private theorem node_le (Λ : Measure X) [IsFiniteMeasure Λ] (hφ : Continuous φ)
    (p q : Terms X) (b c : C(X,E n)) :
    total Λ (node hφ (p,b)) ≤ ∫ i, majorant φ p b q c (φ i) ∂Λ := by
  apply integral_mono (integrable Λ (node hφ (p,b)).continuous)
    (integrable Λ ((test_majorant hφ p b q c).cont.comp hφ))
  exact majorant_self hφ p b q c

omit [IsFiniteMeasure τK] [IsFiniteMeasure τL] in
private theorem eval_le (h : Inequality φ ΛK ΛL ΛD τK τL) (hφ : Continuous φ)
    (p : Parameters X n) :
    evaluation ΛK ΛL ΛD hφ p ≤ upper τK (edges hφ p).1 + upper τL (edges hφ p).2 := by
  rcases p with ⟨⟨k,a⟩,⟨l,b⟩,d,e,c⟩
  have hv := h _ _ _ (test_majorant hφ k a d c) (test_majorant hφ l b e c)
    (test_majorant hφ (d+e) c (d+e) c) (compatible hφ k l d e a b c)
  exact (add_le_add (add_le_add (node_le ΛK hφ k d a c) (node_le ΛL hφ l e b c))
    (node_le ΛD hφ (d+e) (d+e) c c)).trans hv

/-- Four joint measures realize the prescribed source data. The
combined target measures on the two sides need only be dominated
by the corresponding boundary measures. -/
theorem Inequality.plan (h : Inequality φ ΛK ΛL ΛD τK τL) (hφ : Continuous φ) :
    ∃ πK πL πDK πDL : Measure (X × X),
      IsFiniteMeasure πK ∧ IsFiniteMeasure πL ∧ IsFiniteMeasure πDK ∧ IsFiniteMeasure πDL ∧
      Plan φ ΛK ΛL ΛD τK τL πK πL πDK πDL := by
  obtain ⟨πK,πL,πDK,πDL,hK,hL,hDK,hDL,hbK,hbL,he⟩ :=
    realize τK τL (edges hφ) (evaluation ΛK ΛL ΛD hφ) (eval_le h hφ)
  have ht (k l d e : Terms X) (a b c : C(X,E n)) :
      ((∫ z, score φ k.1 k.2 a z ∂πK) + (∫ z, score φ d.1 d.2 c z ∂πDK)) +
      ((∫ z, score φ l.1 l.2 b z ∂πL) + (∫ z, score φ e.1 e.2 c z ∂πDL)) =
      (∫ i, k.1 i + ⟪a i,(φ i).2⟫ ∂ΛK) + (∫ i, l.1 i + ⟪b i,(φ i).2⟫ ∂ΛL) +
      (∫ i, (d.1 i + e.1 i) + ⟪c i,(φ i).2⟫ ∂ΛD) :=
    he ((k,a),(l,b),d,e,c)
  refine ⟨πK,πL,πDK,πDL,hK,hL,hDK,hDL,plan_of_scores hφ ?_ ?_ ?_ hbK hbL⟩
  · intro g r b
    simpa [score] using ht (g,r) 0 0 0 b 0 0
  · intro g r b
    simpa [score] using ht 0 (g,r) 0 0 0 b 0
  · intro g k r s b
    simpa [score] using ht 0 0 (g,r) (k,s) 0 0 b

end Dar.Coupling
