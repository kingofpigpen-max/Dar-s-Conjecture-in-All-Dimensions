module

public import Dar.ChartCells
public import Dar.ChartDensity
public import Dar.ChartMixed

@[expose] public section

/-!
# Joint densities of the section area measures

Pull back the section measures by the normal chart. On a parameter
simplex the mixed area expansion has positive coefficients. Hence
domination at a single interior parameter gives domination of every
coefficient measure. Gluing the resulting densities gives one
representative, smooth in the parameter at almost every normal.
-/

open Set MeasureTheory ConvexBody
open scoped Pointwise ENNReal

namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} {A : Set (U n)} {φ : U n → U j}

private noncomputable def liftMeasure (A : Set (U n)) (φ : U n → U j) (μ : Measure (U j)) :
    Measure (U n) :=
  (μ.comap (fun u : A => φ u.val)).map Subtype.val

private theorem lift_apply (ha : MeasurableSet A) (hφ : Measurable φ) (hi : InjOn φ A)
    (μ : Measure (U j)) {D : Set (U n)} (hd : MeasurableSet D) :
    liftMeasure A φ μ D = μ (φ '' (D ∩ A)) := by
  have := ha.standardBorel
  have h : MeasurableEmbedding (fun u : A => φ u.val) :=
    (hφ.comp measurable_subtype_coe).measurableEmbedding fun x y he =>
      Subtype.ext (hi x.property y.property he)
  rw [liftMeasure,Measure.map_apply measurable_subtype_coe hd,h.comap_apply]
  congr 1
  ext y
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u.val,⟨hu,u.property⟩,rfl⟩
  · rintro ⟨u,⟨hu,hu'⟩,rfl⟩
    exact ⟨⟨u,hu'⟩,hu,rfl⟩

private theorem lift_finite (ha : MeasurableSet A) (hφ : Measurable φ) (hi : InjOn φ A)
    (μ : Measure (U j)) [IsFiniteMeasure μ] : IsFiniteMeasure (liftMeasure A φ μ) := by
  constructor
  rw [lift_apply ha hφ hi _ MeasurableSet.univ]
  exact measure_lt_top _ _

private theorem ac_of_sum {X : Type} [MeasurableSpace X] {η μ : Measure X}
    {m : ℕ} {ν : Fin m → Measure X} {c : Fin m → ℝ}
    (ha : μ ≪ η) (he : μ = ∑ i, ENNReal.ofReal (c i) • ν i) (hc : ∀ i, 0 < c i) (i : Fin m) :
    ν i ≪ η := by
  apply Measure.AbsolutelyContinuous.mk
  intro D _ hD
  have h := ha hD
  rw [he,sum_apply] at h
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)).mp h i (Finset.mem_univ i)
  rw [smul_apply,smul_eq_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left (ENNReal.ofReal_pos.mpr (hc i)).ne'

theorem section_density {n j : ℕ} [NeZero j] (hj : 2 ≤ j)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] (η : Measure (U n)) [IsFiniteMeasure η]
    (Γ : U n → Set Y) (hc : ∀ u, Convex ℝ (Γ u)) (ho : ∀ u, IsOpen (Γ u))
    (hm : ∀ y, MeasurableSet {u | y ∈ Γ u})
    (φ : U n → U j) (hφ : Measurable φ) (A : Set (U n)) (ha : MeasurableSet A)
    (hi : InjOn φ A) (C : Y → ConvexBody (E j)) (Z : ConvexBody (E j))
    (hnull : ∀ y (D : Set (U n)), MeasurableSet D → D ⊆ A → (∀ u ∈ D, y ∈ Γ u) →
      η D = 0 → areaMeasure (j-1) (C y+Z) (φ '' D) = 0)
    (hcell : ∀ m y, y ∈ Cell.region Y m → ∀ D : Set (U n), MeasurableSet D → D ⊆ A →
      (∀ u ∈ D, ∀ i, Cell.point Y m i ∈ Γ u) →
      areaMeasure (j-1) (C y+Z) (φ '' D) = areaMeasure (j-1)
        ((∑ i, Cell.weight Y m i y • C (Cell.point Y m i))+Z) (φ '' D)) :
    ∃ f : U n × Y → ℝ, Measurable f ∧
      (∀ y (D : Set (U n)), MeasurableSet D → D ⊆ A → (∀ u ∈ D, y ∈ Γ u) →
        areaMeasure (j-1) (C y+Z) (φ '' D) =
          η.withDensity (fun u => ENNReal.ofReal (f (u,y))) D) ∧
      (∀ u y, 0 ≤ f (u,y)) ∧ (∀ u y, y ∉ Γ u → f (u,y) = 0) ∧
      ∀ᵐ u ∂η, ContDiffOn ℝ 2 (fun y => f (u,y)) (Γ u) ∧
        ((∀ y ∈ Γ u, 0 < f (u,y)) ∨ (∀ y ∈ Γ u, f (u,y) = 0)) := by
  let ν := fun y => liftMeasure A φ (areaMeasure (j-1) (C y+Z))
  let R := fun m => {u | ∀ i, Cell.point Y m i ∈ Γ u}
  have hr (m) : MeasurableSet (R m) := by
    simp only [R,ofPred_forall]
    exact MeasurableSet.iInter fun i => hm _
  have hb (m) (y) (hy : y ∈ Cell.region Y m) (u) (hu : u ∈ R m) : y ∈ Γ u := by
    have h := (hc u).sum_mem (fun i _ => (hy i).le) (Cell.sum m y) (fun i _ => hu i)
    rwa [Cell.combine] at h
  have hcov (u y) : y ∈ Γ u ↔ ∃ i, u ∈ R i ∧ y ∈ Cell.region Y i := by
    constructor
    · intro hy
      obtain ⟨m,h₁,h₂⟩ := Cell.cover (ho u) hy
      exact ⟨m,h₂,h₁⟩
    · rintro ⟨m,hu,hy⟩
      exact hb m y hy u hu
  have hp (m) : ∃ (k : ℕ) (d : Fin k → Y → ℝ) (μ : Fin k → Measure (U n)),
      (∀ i, IsFiniteMeasure (μ i) ∧ μ i ≪ η ∧ ContDiffOn ℝ 2 (d i) (Cell.region Y m) ∧
        ∀ y ∈ Cell.region Y m, 0 < d i y) ∧
      ∀ y ∈ Cell.region Y m, (ν y).restrict (R m) = ∑ i, ENNReal.ofReal (d i y) • μ i := by
    rcases (Cell.region Y m).eq_empty_or_nonempty with h | ⟨y₀,hy₀⟩
    · exact ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp [h]⟩
    obtain ⟨k,d,μ,hd,he⟩ := mixed_expansion hj (Vertex Y) (fun i => C (Cell.point Y m i)) Z
    let b := fun y i => Cell.weight Y m i y
    let M := fun i => (liftMeasure A φ (μ i)).restrict (R m)
    have heq (y) (hy : y ∈ Cell.region Y m) :
        (ν y).restrict (R m) = ∑ i, ENNReal.ofReal (d i (b y)) • M i := by
      ext D hD
      rw [Measure.restrict_apply hD,lift_apply ha hφ hi _ (hD.inter (hr m)),
        hcell m y hy _ ((hD.inter (hr m)).inter ha) inter_subset_right
          (fun _ hu => hu.1.2),he (b y) hy,sum_apply,sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold M
      rw [smul_apply,smul_apply,Measure.restrict_apply hD,
        lift_apply ha hφ hi _ (hD.inter (hr m))]
    have hac : (ν y₀).restrict (R m) ≪ η := by
      apply Measure.AbsolutelyContinuous.mk
      intro D hD hz
      rw [Measure.restrict_apply hD,lift_apply ha hφ hi _ (hD.inter (hr m))]
      exact hnull _ _ ((hD.inter (hr m)).inter ha) inter_subset_right
        (fun u hu => hb m y₀ hy₀ u hu.1.2) (measure_mono_null (fun _ hu => hu.1.1) hz)
    have hb' : ContDiff ℝ 2 b := contDiff_pi.mpr (Cell.smooth Y m)
    refine ⟨k,fun i => d i ∘ b,M,fun i => ⟨?_,?_,((hd i).2.1.comp hb').contDiffOn,
      fun y hy => (hd i).2.2 _ hy⟩,heq⟩
    · have := (hd i).1
      have := lift_finite ha hφ hi (μ i)
      unfold M
      infer_instance
    · exact ac_of_sum hac (heq _ hy₀) (fun i => (hd i).2.2 _ hy₀) i
  obtain ⟨f,hf,hν,hf'⟩ := chart_density η Γ ν R (Cell.region Y) hc hr (Cell.isOpen Y) hcov hp
  refine ⟨f,hf,?_,hf'⟩
  intro y D hD hDA hΓ
  rw [← hν y,Measure.restrict_apply hD,inter_eq_self_of_subset_left
    (show D ⊆ {u | y ∈ Γ u} from fun u hu => hΓ u hu),lift_apply ha hφ hi _ hD,
    inter_eq_self_of_subset_left hDA]

end Dar.Boundary.Chart
