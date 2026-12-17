module

public import Dar.PrekopaApplication
public import TauCeti.Analysis.Convex.Midpoint

@[expose] public section

/-!
# Extending a midpoint identity on an open convex set

Use a ball about an interior point to continue the function along
every ray. For two points and their midpoint one can choose the same
contraction into the ball. Hence the continuation preserves midpoints.
-/

open Set Filter Topology Metric

namespace Dar.Transverse

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set X} {f : X → Y}

private theorem midpoint_le {g : X → ℝ} (hc : Convex ℝ O) (hg : ContinuousOn g O)
    (hm : ∀ x ∈ O, ∀ y ∈ O, g (midpoint ℝ x y) = midpoint ℝ (g x) (g y)) :
    ConvexOn ℝ O g := by
  apply TauCeti.convexOn_of_midpoint hc hg.upperSemicontinuousOn
  intro x hx y hy
  rw [hm x hx y hy,midpoint_eq_smul_add,invOf_eq_inv,smul_eq_mul]
  exact le_of_eq (by ring)

theorem segment_of_midpoint (hc : Convex ℝ O) (hf : ContinuousOn f O)
    (hm : ∀ x ∈ O, ∀ y ∈ O, f (midpoint ℝ x y) = midpoint ℝ (f x) (f y))
    {x y : X} (hx : x ∈ O) (hy : y ∈ O) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    f (x + t • (y-x)) = f x + t • (f y - f x) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  have hp (L : StrongDual ℝ Y) : L (f (x + t • (y-x))) ≤ L (f x + t • (f y - f x)) := by
    have h := midpoint_le hc (L.continuous.comp_continuousOn hf) (by
      intro a ha b hb
      simp only [Function.comp_apply,hm a ha b hb]
      simp only [midpoint_eq_smul_add,map_smul,map_add])
    have he := h.2 hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [show (1-t) • x + t • y = x + t • (y-x) by module] at he
    simp only [Function.comp_apply,smul_eq_mul] at he
    rw [map_add,map_smul,map_sub,smul_eq_mul]
    linarith
  intro L
  apply le_antisymm (hp L)
  simpa using hp (-L)

theorem extend_midpoint (hO : IsOpen O) (hc : Convex ℝ O) (hf : ContinuousOn f O)
    (hm : ∀ x ∈ O, ∀ y ∈ O, f (midpoint ℝ x y) = midpoint ℝ (f x) (f y)) :
    ∃ R : X →ᴬ[ℝ] Y, EqOn R f O := by
  rcases O.eq_empty_or_nonempty with h|⟨c,hc'⟩
  · exact ⟨0,by simp [h]⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hO c hc'
  let s (x : X) := r / (r + ‖x-c‖)
  let p (x : X) := c + s x • (x-c)
  have hs (x : X) : 0 < s x := by unfold s; positivity
  have hs' (x : X) : s x ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
  have hp (x : X) : p x ∈ O := by
    apply hball
    rw [mem_ball,dist_eq_norm,show p x - c = s x • (x-c) by unfold p; abel,
      norm_smul,Real.norm_of_nonneg (hs x).le]
    unfold s
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hr]
  let g (x : X) := f c + (s x)⁻¹ • (f (p x)-f c)
  have cs : Continuous s := by
    apply continuous_const.div (by fun_prop)
    exact fun _ => (by positivity)
  have cp : Continuous p := continuous_const.add (cs.smul (continuous_id.sub continuous_const))
  have cg : Continuous g := continuous_const.add ((cs.inv₀ (fun x => (hs x).ne')).smul
    ((hf.comp_continuous cp hp).sub continuous_const))
  have he : EqOn g f O := by
    intro x hx
    have hx' := segment_of_midpoint hc hf hm hc' hx ⟨(hs x).le,hs' x⟩
    unfold g p
    rw [hx',add_sub_cancel_left,inv_smul_smul₀ (hs x).ne',add_sub_cancel]
  have ht (x : X) {t : ℝ} (ht : 0 < t) (ht' : t ≤ s x) :
      f (c+t • (x-c)) = f c + t • (g x-f c) := by
    have hx := segment_of_midpoint hc hf hm hc' (hp x)
      (show t/s x ∈ Icc (0:ℝ) 1 from ⟨(div_pos ht (hs x)).le,(div_le_one (hs x)).mpr ht'⟩)
    rw [show p x - c = s x • (x-c) by unfold p; abel,
      smul_smul,div_mul_cancel₀ _ (hs x).ne'] at hx
    rw [hx]
    unfold g
    rw [add_sub_cancel_left,smul_smul,div_eq_mul_inv]
  have hg (x y : X) : g (midpoint ℝ x y) = midpoint ℝ (g x) (g y) := by
    let t := min (s (midpoint ℝ x y)) (min (s x) (s y))
    have ht₀ : 0 < t := lt_min (hs _) (lt_min (hs _) (hs _))
    have hx : t ≤ s x := (min_le_right _ _).trans (min_le_left _ _)
    have hy : t ≤ s y := (min_le_right _ _).trans (min_le_right _ _)
    have hi (a : X) (ha : t ≤ s a) : c + t • (a-c) ∈ O := by
      have h₁ := hc hc' (hp a) (sub_nonneg.mpr ((div_le_one (hs a)).mpr ha))
        (div_pos ht₀ (hs a)).le (sub_add_cancel 1 (t / s a))
      rw [show (1-t/s a) • c + (t/s a) • p a = c + (t/s a) • (p a-c) by module,
        show p a - c = s a • (a-c) by unfold p; abel,smul_smul,
        div_mul_cancel₀ _ (hs a).ne'] at h₁
      exact h₁
    have hz := hm _ (hi x hx) _ (hi y hy)
    rw [show midpoint ℝ (c+t • (x-c)) (c+t • (y-c)) =
        c+t • (midpoint ℝ x y-c) by simp only [midpoint_eq_smul_add,invOf_eq_inv]; module,
      ht _ ht₀ (min_le_left _ _),ht x ht₀ hx,ht y ht₀ hy] at hz
    apply smul_right_injective Y ht₀.ne'
    simp only [midpoint_eq_smul_add,invOf_eq_inv] at hz ⊢
    linear_combination (norm := module) hz
  exact ⟨⟨AffineMap.ofMapMidpoint g hg cg,cg⟩,he⟩

end Dar.Transverse
