module

public import Dar.Prism
public import Dar.Division
public import Dar.SymmetricChoice
public import Dar.SmoothComparison
public import Dar.SumComparison

@[expose] public section

/-!
# Descent along a line of contact

In the rank-one case a normalized minimizing pair admits a maximal slab.
Subdivide the two bodies in equal volume fractions. The thin middle pieces
give the reverse inequality for the best constants in successive dimensions.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar
variable {j n : ℕ} {w : ℝ} {P : Bodies (j + 1)}

theorem Prism.Window.no_drop (V : Prism.Window P) (hj : 2 ≤ j)
    (hw : 1/2 < w) (hw' : w < 1) (hp : (model.data w).Minimizer w (j+1) P)
    (ht : Division.ThinStrips V.X V.Y) :
    (model.data w).D j ≤ (model.data w).D (j+1) := by
  have h := ht.lower model (by omega) hw hw' V.hx V.hy V.cx V.cy
  have hv : volume.real V.X * volume.real V.Y = P.volumes.prodVol := by
    rcases V.volumes with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂]
    · exact rfl
    · exact mul_comm _ _
  rw [hv, V.sum] at h
  rw [hp.attained]
  change _ ≤ P.volumes.quotient w (j+1)
  rw [DarVolumes.quotient, show P.volumes.maxVol = 1 from hp.normalized, Real.one_rpow, mul_one]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos P.volumes.prod_pos _)).mpr h

/-- A strict decrease excludes *every* normalized minimizing pair
with one contact measure carried by a line. -/
theorem no_line_of_drop (hj : 2 ≤ j) (hw : 1/2 < w) (hw' : w < 1)
    (hd : (model.data w).D (j+1) < (model.data w).D j)
    (hp : (model.data w).Minimizer w (j+1) P) : ¬ model.line (j+1) P := by
  intro hl
  have hs := hd.trans_le (model.best_bounds hw hw' (show 1 ≤ j by omega)).2.2
  obtain ⟨V⟩ := Prism.window hw hw' hp hs hl
  exact hd.not_ge (V.no_drop hj hw hw' hp (Division.thin_strips (G := model) hj hw hw' hp V))

/-- The least contact rank in the first dimension of failure would be
at least two. This conclusion is independent of any cap argument. -/
theorem high_of_drop (hj : 2 ≤ j) (hw : 1/2 < w) (hw' : w < 1)
    (hd : (model.data w).D (j+1) < (model.data w).D j) :
    ∃ P, (model.data w).HighMinimizer w contactRank j P := by
  classical
  have hs := hd.trans_le (model.best_bounds hw hw' (show 1 ≤ j by omega)).2.2
  obtain ⟨Q, hQ⟩ := model.exists_minimizer hw hw' (Nat.succ_pos j)
  have hrs : ∃ r, ∃ T, (model.data w).Minimizer w (j+1) T ∧ contactRank (j+1) T = r :=
    ⟨_, Q, hQ, rfl⟩
  obtain ⟨P,hp,hr⟩ := Nat.find_spec hrs
  have hmin : ∀ T, (model.data w).Minimizer w (j+1) T →
      contactRank (j+1) P ≤ contactRank (j+1) T := by
    intro T hT
    rw [hr]
    exact Nat.find_min' hrs ⟨T,hT,rfl⟩
  refine ⟨P,hj,hs,hp,hmin,?_⟩
  have hn := mt (contactRank_one P (Nat.succ_pos j)).mp (no_line_of_drop hj hw hw' hd hp)
  have := contactRank_pos P
  omega

/-- A strict decrease supplies a selected minimizing pair with an
actual nonvanishing family of cap moments and odd sphere degree. -/
theorem configuration_of_drop (hj : 2 ≤ j) (hw : 1/2 < w) (hw' : w < 1)
    (hd : (model.data w).D (j+1) < (model.data w).D j) :
    ∃ r, Nonempty (Configuration w j r) := by
  obtain ⟨Q,hq⟩ := high_of_drop hj hw hw' hd
  exact ⟨_,configuration_of_high hw hw' hq⟩

/-- One can in addition arrange that all nonempty orthogonal fibers
are balls with affine radii whenever the contact span is proper. -/
theorem affine_of_drop (hj : 2 ≤ j) (hw : 1/2 < w) (hw' : w < 1)
    (hd : (model.data w).D (j+1) < (model.data w).D j) :
    ∃ r, ∃ A : Configuration w j r, A.Affine := by
  obtain ⟨r,⟨A⟩⟩ := configuration_of_drop hj hw hw' hd
  exact ⟨r,A.exists_affine⟩

open Boundary Competitor Perturbed ConvexBody

/-- The remaining input in dimensions at least four concerns closed
forms on the open normal levels of a single regularized pair. -/
structure Remaining : Prop where
  forms : ∀ {n : ℕ} [NeZero n] {w ε : ℝ} {K₀ L₀ A B : ConvexBody (E n)} {s t : ℝ}
    (P : RegularPair w ε K₀ L₀), 4 ≤ n → 1/2 < w → w < 1 → 0 < ε →
    0 < s → P.K = A+s • unitBall n → 0 < t → P.L = B+t • unitBall n → P.LocalMonotonicity A B

/-- The same strict factor works for every sufficiently small perturbation,
every interior origin, and every middle degree. -/
theorem Remaining.comparison (h : Remaining) {r : ℕ} (A : Configuration w j r)
    (_ha : A.Affine) (hn : 4 ≤ j+1) : A.UniformComparison := by
  have hl : SumLower (j+1) w :=
    sum_lower (by omega) A.lower A.upper
  obtain ⟨b,δ,hb,hδ,hd⟩ := contact_comparison (by omega) A.lower A.upper
    A.selected.position A.selected.minimum A.drop hl
  refine ⟨b,δ,hb,hδ,?_⟩
  intro ε hε P
  obtain ⟨⟨s,X,hs,he⟩,⟨t,Y,ht,hf⟩⟩ :=
    P.minimum.ball_summands (by omega) A.lower A.upper hε.1
  exact (h.forms P hn A.lower A.upper hε.1 hs he ht hf).comparison
    hn A.lower A.upper hε.1 hl hs he ht hf hb (hd ε hε P hs he ht hf)

theorem Remaining.estimates (h : Remaining) {r : ℕ} (A : Configuration w j r)
    (ha : A.Affine) (hn : 4 ≤ j+1) : A.Estimates :=
  A.estimates_of_comparison ha (h.comparison A ha hn)

/-- The step out of the plane uses no estimates in middle degrees. -/
theorem step_of_estimates (hw : 1/2 < w) (hw' : w < 1) (hj : 2 ≤ j)
    (h : ∀ {r : ℕ} (A : Configuration w j r), A.Affine → 4 ≤ j+1 → A.Estimates) :
    (model.data w).D (j+1) = (model.data w).D j := by
  have hpr := model.products w hw hw'
  refine le_antisymm ((model.data w).product_step hw hw' (model.best hw hw' hpr)
    hpr (show 1 ≤ j by omega)) (le_of_not_gt ?_)
  intro hd
  obtain ⟨r,A,hA⟩ := affine_of_drop hj hw hw' hd
  exact A.impossible hA (h A hA)

theorem Remaining.step (h : Remaining) (hw : 1/2 < w) (hw' : w < 1) (hj : 2 ≤ j) :
    (model.data w).D (j+1) = (model.data w).D j :=
  step_of_estimates hw hw' hj h.estimates

/-- Induct on the best constant at each weight, starting with Xi and
Leng's planar inequality, and then optimize over the weight. -/
theorem Remaining.bound (h : Remaining) (hn : 2 ≤ n) (P : Bodies n) : P.Bound := by
  apply (P.bound_iff (by omega)).mpr
  intro w hw hw'
  have eq : (model.data w).D n = 1 := by
    clear P
    induction n, hn using Nat.le_induction with
    | base => exact model.best_plane hw hw'
    | succ j hj ih => exact (h.step hw hw' hj).trans ih
  exact eq.ge.trans ((model.best hw hw' (model.products w hw hw')).lower n (by omega) P)

/-- The general-dimensional theorem is conditional on local monotonicity for closed forms.
The planar base, the infimum, the contact measures and the first variations
are proved in this library. -/
theorem dar_conditional (h : Remaining) (hn : 2 ≤ n) (K L : Set (Space n))
    (k : IsCompact K) (l : IsCompact L) (ck : Convex ℝ K) (cl : Convex ℝ L)
    (ik : (interior K).Nonempty) (il : (interior L).Nonempty) :
    ∃ z : Space n, let M := volume.real (K ∩ shift z L)
                  0 < M ∧ (∀ y, volume.real (K ∩ shift y L) ≤ M) ∧
                  M ^ (n : ℝ)⁻¹ + (volume.real K * volume.real L / M) ^ (n : ℝ)⁻¹ ≤
                    volume.real (K + L) ^ (n : ℝ)⁻¹ :=
  dar_sets_of_bound (h.bound hn) K L k l ck cl ik il

theorem stability_conditional (h : Remaining) (hn : 2 ≤ n) (P : Bodies n) :
    P.StrongStability :=
  P.strong_stability (by omega) (h.bound hn)

end Dar
