module

public import Dar.SelectionCost
public import Dar.SelectionMatrix

@[expose] public section

/-!
# Closedness of the selection constraint

The cylinder determined by a linear map may be unbounded. To pass to a
limit we shrink each fixed compact test body by a factor tending to one.
The estimate only involves the radius of the test body.
-/

open MeasureTheory Set Filter
open scoped Pointwise Topology

namespace Dar.Selection

open Competitor Dar.Dual

variable {n r : ℕ} {T : E n →L[ℝ] E r} {K L : ConvexBody (E n)} {w : ℝ}
variable {α : Type*} {l : Filter α} {τ : α → E n →L[ℝ] E r}

/-- Pointwise limits of positively homogeneous functionals preserve
the cylinder bound, even when the defining maps vary. -/
theorem cylinder_limit [l.NeBot] {F : α → ConvexBody (E n) → ℝ}
    {G : ConvexBody (E n) → ℝ} {b : α → ℝ} {c : ℝ}
    (hT : Tendsto τ l (𝓝 T)) (hb : Tendsto b l (𝓝 c))
    (hlim : ∀ X, Tendsto (fun i => F i X) l (𝓝 (G X)))
    (hscale : ∀ i X (a : ℝ), 0 < a → F i (a • X) = a * F i X)
    (hbound : ∀ᶠ i in l, ∀ X : ConvexBody (E n), (∀ x ∈ X, ‖τ i x‖ ≤ 1) → F i X ≤ b i)
    (X : ConvexBody (E n)) (hx : ∀ x ∈ X, ‖T x‖ ≤ 1) :
    G X ≤ c := by
  obtain ⟨R,hR,hxR⟩ := X.isCompact.isBounded.exists_pos_norm_le
  let a (i : α) := 1 + ‖τ i - T‖ * R
  have ha : Tendsto a l (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) (f := l) |>.add
      ((hT.sub (tendsto_const_nhds (x := T))).norm.mul_const R)
    simpa only [sub_self,norm_zero,zero_mul,add_zero] using h
  have hlim' : Tendsto (fun i => a i * b i) l (𝓝 c) := by
    simpa only [one_mul] using ha.mul hb
  apply le_of_tendsto_of_tendsto (hlim X) hlim'
  filter_upwards [hbound] with i hi
  have hp : 0 < a i := by unfold a; positivity
  have had : ∀ y ∈ (a i)⁻¹ • X, ‖τ i y‖ ≤ 1 := by
    intro y hy
    rw [← SetLike.mem_coe,ConvexBody.coe_smul] at hy
    obtain ⟨x,hx',rfl⟩ := hy
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_le_iff₀ hp,mul_one]
    have hdiff : ‖(τ i - T) x‖ ≤ ‖τ i - T‖ * R :=
      ((τ i - T).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hxR x hx') (norm_nonneg _))
    have hle := (norm_add_le (T x) ((τ i - T) x)).trans (add_le_add (hx x hx') hdiff)
    rw [sub_apply,add_sub_cancel] at hle
    exact hle
  have h := hi _ had
  rw [hscale _ _ _ (inv_pos.mpr hp), inv_mul_le_iff₀ hp] at h
  exact h

/-- Closedness for weak limits of the measures, expressed using the
continuous support functions that occur in the objective. -/
theorem feasible_limit [l.NeBot] {σ : α → Measure (U n)} {μ : Measure (U n)}
    {b : α → ℝ} {c : ℝ} (hT : Tendsto τ l (𝓝 T)) (hb : Tendsto b l (𝓝 c))
    (hμ : ∀ X : ConvexBody (E n), Tendsto (fun i => ∫ u, h X u ∂σ i) l
      (𝓝 (∫ u, h X u ∂μ)))
    (hf : ∀ᶠ i in l, Feasible (τ i) (σ i) (b i)) : Feasible T μ c := by
  refine cylinder_limit (F := fun i => pair (σ i)) (G := pair μ) hT hb
    (fun X => (hμ X).const_mul _) ?_ hf
  intro i X a ha
  have he : h (a • X) = fun u => a * h X u :=
    funext fun _ => ConvexBody.innerSupportFun_smul ha.le _ _
  unfold pair
  rw [he,integral_const_mul,mul_left_comm]

private theorem map_inverse (e : E n ≃L[ℝ] E n) (X : ConvexBody (E n)) :
    (X.map e.symm.toContinuousLinearMap).map e.toContinuousLinearMap = X := by
  apply SetLike.coe_injective
  rw [ConvexBody.coe_map,ConvexBody.coe_map,Set.image_image]
  change (fun x => e (e.symm x)) '' (X : Set (E n)) = _
  simp

private theorem inverse_test (e : E n ≃L[ℝ] E n) {X : ConvexBody (E n)}
    (hx : ∀ x ∈ X, ‖(T.comp e.symm.toContinuousLinearMap) x‖ ≤ 1) :
    ∀ y ∈ X.map e.symm.toContinuousLinearMap, ‖T y‖ ≤ 1 := by
  intro y hy
  rw [← SetLike.mem_coe,ConvexBody.coe_map] at hy
  obtain ⟨x,hx',rfl⟩ := hy
  exact hx x hx'

/-- The cylinder bound expressed entirely in terms of the two bodies. -/
def Admissible (w : ℝ) (T : E n →L[ℝ] E r) (K L : ConvexBody (E n)) : Prop :=
  ∀ X : ConvexBody (E n), (∀ x ∈ X, ‖T x‖ ≤ 1) → cost w K L X ≤ 2*w-1

/-- Closedness of the geometric constraint. Only the limiting pair
needs to have nonempty interiors. -/
theorem admissible_limit [l.NeBot] {k m : α → ConvexBody (E n)} (hn : 0 < n) (w : ℝ)
    (hK : (interior (K : Set (E n))).Nonempty)
    (hL : (interior (L : Set (E n))).Nonempty)
    (hT : Tendsto τ l (𝓝 T)) (hk : Tendsto k l (𝓝 K)) (hl : Tendsto m l (𝓝 L))
    (hm : ∀ i, Admissible w (τ i) (k i) (m i)) : Admissible w T K L :=
  cylinder_limit (F := fun i => cost w (k i) (m i)) (G := cost w K L)
    hT (tendsto_const_nhds (x := 2*w-1))
    (fun X => tendsto_cost hn w hK hL hk hl (tendsto_const_nhds (x := X)))
    (fun i X _ ha => cost_smul hn w (k i) (m i) X ha.le) (Eventually.of_forall hm)

/-- Pull tests back by the inverse map. The codomain coordinates of T
are fixed as the ambient bodies are transformed. -/
theorem Admissible.map (h : Admissible w T K L) (hn : 0 < n) (e : E n ≃L[ℝ] E n) :
    Admissible w (T.comp e.symm.toContinuousLinearMap)
      (K.map e.toContinuousLinearMap) (L.map e.toContinuousLinearMap) := by
  intro X hx
  have he := cost_map hn w e K L (X.map e.symm.toContinuousLinearMap)
  rw [map_inverse] at he
  exact he.le.trans (h _ (inverse_test e hx))

theorem admissible_map_iff (hn : 0 < n) (e : E n ≃L[ℝ] E n) :
    Admissible w (T.comp e.symm.toContinuousLinearMap)
      (K.map e.toContinuousLinearMap) (L.map e.toContinuousLinearMap) ↔ Admissible w T K L := by
  refine ⟨fun h X hx => ?_,fun h => h.map hn e⟩
  rw [← cost_map hn w e]
  apply h
  intro y hy
  rw [← SetLike.mem_coe,ConvexBody.coe_map] at hy
  obtain ⟨x,hx',rfl⟩ := hy
  change ‖T (e.symm (e x))‖ ≤ 1
  rw [e.symm_apply_apply]
  exact hx x hx'

theorem admissible_translate_iff (hn : 0 < n) (a b : E n) :
    Admissible w T (a +ᵥ K) (b +ᵥ L) ↔ Admissible w T K L := by
  have he : cost w (a +ᵥ K) (b +ᵥ L) = cost w K L := by
    funext X
    simpa only [zero_vadd] using cost_translate hn w a b 0 K L X
  unfold Admissible
  rw [he]

theorem Admissible.translate (h : Admissible w T K L) (hn : 0 < n) (a b : E n) :
    Admissible w T (a +ᵥ K) (b +ᵥ L) :=
  (admissible_translate_iff hn a b).mpr h

theorem admissible_iff_of_cost {μ : Measure (U n)} (hw : 1/2 < w)
    (he : ∀ X : ConvexBody (E n), cost w K L X = (2*w-1) * pair μ X) :
    Admissible w T K L ↔ Feasible T μ 1 := by
  have hd : 0 < 2*w-1 := by linarith
  have hle (X : ConvexBody (E n)) : cost w K L X ≤ 2*w-1 ↔ pair μ X ≤ 1 := by
    rw [he]
    simpa only [mul_one] using (mul_le_mul_iff_right₀ hd :
      (2*w-1) * pair μ X ≤ (2*w-1) * 1 ↔ pair μ X ≤ 1)
  exact ⟨fun h X hx => (hle X).mp (h X hx),fun h X hx => (hle X).mpr (h X hx)⟩

end Dar.Selection

namespace Dar.Competitor

open Dar.Selection

/-- At a minimizing position the Euler–Lagrange identities identify
the two geometric constraints with those for the contact measures. -/
theorem Position.admissible_iff {n r : ℕ} {w : ℝ} {P : Bodies n}
    {K L C : ConvexBody (E n)} {μ ν : Measure (U n)} (pos : Position P K L C)
    (hn : 0 < n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (hc : Contacts K L C μ ν)
    (T : E n →L[ℝ] E r) :
    (Admissible w T K L ↔ Feasible T μ 1) ∧
      (Admissible w T L K ↔ Feasible T ν 1) :=
  ⟨admissible_iff_of_cost hw (fun X => (pos.cost_eq hn hw hw' hp hc X).1),
    admissible_iff_of_cost hw (fun X => (pos.cost_eq hn hw hw' hp hc X).2)⟩

end Dar.Competitor
