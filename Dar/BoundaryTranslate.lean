module

public import Dar.BoundaryLower
public import Dar.BoundaryPositions

@[expose] public section

/-!
# Returning a common position to the original intersection

A feasible pair of translations embeds the intersection in both
summands. Maximality forces equality with the new intersection.
Translating the tests then keeps the boundary measures of the
intersection fixed.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise

namespace Dar.Boundary
open Competitor Perturbed

variable {n : ℕ} {K₀ L₀ K L C : ConvexBody (E n)} {F G H : U n × E n → ℝ}
  {w ε : ℝ} {p : E n × E n} {μ ν : Measure (U n × E n)}

/-- A change of origin in the position argument of a test. -/
noncomputable def translate (F : U n × E n → ℝ) (a : E n) (z : U n × E n) : ℝ :=
  F (z.1,a+z.2)

theorem Test.translate (hF : Test F) (a : E n) : Test (Boundary.translate F a) := by
  refine ⟨hF.cont.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)),
    fun _ => hF.nonneg _, ?_⟩
  intro u
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ r s hr hs hrs
  have h := (hF.convex u).2 (mem_univ (a+x)) (mem_univ (a+y)) hr hs hrs
  rw [smul_add, smul_add, add_add_add_comm, ←add_smul, hrs, one_smul] at h
  exact h

private theorem translated_tests
    (hle : ∀ (u : U n) (x y : E n), H (u,x+y) ≤ F (u,x) + G (u,y)) (a b : E n) :
    ∀ (u : U n) (x y : E n), translate H (a+b) (u,x+y) ≤
      translate F a (u,x) + translate G b (u,y) := by
  intro u x y
  simpa only [translate, add_add_add_comm a b x y] using hle u (a+x) (b+y)

theorem cost_translate (μ ν : Measure (U n × E n)) (F G : U n × E n → ℝ)
    (p : E n × E n) :
    cost μ ν (translate F (-p.1)) (translate G (-p.2)) p = cost μ ν F G 0 := by
  simp [cost, translate, ← add_assoc, add_comm _ p.1, add_comm _ p.2]

private theorem max_shift (h : Normalized K L) (a b z : E n) :
    volume.real ((↑(a +ᵥ K) : Set (E n)) ∩ (z +ᵥ (↑(b +ᵥ L) : Set (E n)))) ≤ 1 := by
  rw [coe_vadd,coe_vadd,vadd_vadd,Measure.real,← measure_vadd volume (-a),
    vadd_set_inter,vadd_vadd,vadd_vadd,neg_add_cancel,zero_vadd]
  exact h.maximum _

/-- Every feasible position gives a minimizing pair with exactly the
prescribed intersection. -/
theorem minimizer_at_position (hmin : Minimizer w ε K₀ L₀ K L)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L) (hp : p ∈ positions K L C) :
    Minimizer w ε K₀ L₀ (-p.1 +ᵥ K) (-p.2 +ᵥ L) ∧
      (C : Set (E n)) = (↑(-p.1 +ᵥ K) : Set (E n)) ∩ ↑(-p.2 +ᵥ L) := by
  have hvol : volume.real (C : Set (E n)) = 1 := hi ▸ hmin.unit
  have hC : (interior (C : Set (E n))).Nonempty := by
    by_contra! he
    have hz : volume (C : Set (E n)) = 0 := C.convex.addHaar_eq_zero_iff_interior_eq_empty.mpr he
    simp [Measure.real, hz] at hvol
  have hle : (C : Set (E n)) ⊆ (↑(-p.1 +ᵥ K) : Set (E n)) ∩ ↑(-p.2 +ᵥ L) := by
    rw [coe_vadd, coe_vadd]
    intro x hx
    exact ⟨⟨x+p.1, (hp x hx).1, by simp [vadd_eq_add, add_left_comm]⟩,
      ⟨x+p.2, (hp x hx).2, by simp [vadd_eq_add, add_left_comm]⟩⟩
  have hm := max_shift hmin.toNormalized (-p.1) (-p.2) 0
  rw [zero_vadd] at hm
  have he := PaperLib.Convex.eq_of_subset_of_volume_real_le C.isClosed
    ((-p.1 +ᵥ K).convex.inter (-p.2 +ᵥ L).convex) hC hle
    ((-p.1 +ᵥ K).isCompact.inter (-p.2 +ᵥ L).isCompact).isBounded (hm.trans_eq hvol.symm)
  refine ⟨⟨⟨by rw [←he, hvol], max_shift hmin.toNormalized _ _⟩, ?_, ?_⟩, he⟩
  · rw [T_vadd]
    exact hmin.positive
  · rw [quotient_vadd]
    exact hmin.minimal

variable [NeZero n]

/-- The normal is unchanged by a translation, while the boundary
point moves by the same vector as the body. -/
theorem integral_joint_vadd (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty)
    (hF : Continuous F) (a : E n) :
    (∫ z, F z ∂joint (a +ᵥ K)) = ∫ z, translate F a z ∂joint K := by
  have hi : (interior (↑(a +ᵥ K) : Set (E n))).Nonempty := by
    rw [coe_vadd,interior_vadd]
    exact hK.image _
  have hp := surf_shift K a
  have hf : Continuous (translate F a) :=
    hF.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))
  rw [joint, joint, integral_map (ae_pair hn hi) hF.aestronglyMeasurable,
    integral_map (ae_pair hn hK) hf.aestronglyMeasurable, ←hp.map_eq,
    integral_map hp.measurable.aemeasurable]
  · apply integral_congr_ae
    filter_upwards [ae_shift hn hK a] with x hx
    change F (normal (a +ᵥ K) (a+x),a+x) = F (normal K x,a+x)
    rw [show normal (a +ᵥ K) (a+x) = normal K x from hx]
  · rw [hp.map_eq]
    exact (hF.measurable.comp_aemeasurable (ae_pair hn hi)).aestronglyMeasurable

private theorem sum_integral_vadd (hn : 2 ≤ n)
    (hK : (0 : E n) ∈ interior (K : Set (E n)))
    (hL : (0 : E n) ∈ interior (L : Set (E n))) (hH : Continuous H)
    (a b : E n) (ε : ℝ) :
    (∫ z, H (z.1,z.2 - σ ε ((a +ᵥ K)+(b +ᵥ L)) • z.1.val)
      ∂joint (Z ε ((a +ᵥ K)+(b +ᵥ L)))) =
    ∫ z, translate H (a+b) (z.1,z.2 - σ ε (K+L) • z.1.val) ∂joint (Z ε (K+L)) := by
  have hf : Continuous (fun z : U n × E n => H (z.1,z.2 - σ ε (K+L) • z.1.val)) := by
    fun_prop
  rw [Selection.sum_translate, Z_vadd, σ_vadd,
    integral_joint_vadd hn ⟨0,interior_Z_sum hK hL ε⟩ hf]
  simp only [translate, add_sub_assoc]

/-- Translate the single position furnished by minimax to the original
intersection. The cost now involves no displacement. -/
theorem translate_position (hn : 2 ≤ n) (hmin : Minimizer w ε K₀ L₀ K L)
    (hK : (0 : E n) ∈ interior (K : Set (E n)))
    (hL : (0 : E n) ∈ interior (L : Set (E n)))
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L) (hp : p ∈ positions K L C)
    (h : ∀ F G H : U n × E n → ℝ, Test F → Test G → Test H →
      (∀ (u : U n) (x y : E n), H (u,x+y) ≤ F (u,x) + G (u,y)) →
      ratio w ε K₀ L₀ K L * (∫ z, H (z.1,z.2 - σ ε (K+L) • z.1.val) ∂joint (Z ε (K+L))) +
        (2*w-1)*(v K*v L)^w * cost μ ν F G p ≤
        prefactor w ε K L / volume.real (K : Set (E n)) * (∫ z, F z ∂joint K) +
        prefactor w ε K L / volume.real (L : Set (E n)) * (∫ z, G z ∂joint L)) :
    Minimizer w ε K₀ L₀ (-p.1 +ᵥ K) (-p.2 +ᵥ L) ∧
    (C : Set (E n)) = (↑(-p.1 +ᵥ K) : Set (E n)) ∩ ↑(-p.2 +ᵥ L) ∧
    ∀ F G H : U n × E n → ℝ, Test F → Test G → Test H →
      (∀ (u : U n) (x y : E n), H (u,x+y) ≤ F (u,x) + G (u,y)) →
      ratio w ε K₀ L₀ (-p.1 +ᵥ K) (-p.2 +ᵥ L) *
        (∫ z, H (z.1,z.2 - σ ε ((-p.1 +ᵥ K)+(-p.2 +ᵥ L)) • z.1.val)
          ∂joint (Z ε ((-p.1 +ᵥ K)+(-p.2 +ᵥ L)))) +
        (2*w-1)*(v (-p.1 +ᵥ K)*v (-p.2 +ᵥ L))^w * cost μ ν F G 0 ≤
        prefactor w ε (-p.1 +ᵥ K) (-p.2 +ᵥ L) / volume.real (↑(-p.1 +ᵥ K) : Set (E n)) *
          (∫ z, F z ∂joint (-p.1 +ᵥ K)) +
        prefactor w ε (-p.1 +ᵥ K) (-p.2 +ᵥ L) / volume.real (↑(-p.2 +ᵥ L) : Set (E n)) *
          (∫ z, G z ∂joint (-p.2 +ᵥ L)) := by
  obtain ⟨hm, he⟩ := minimizer_at_position hmin hi hp
  refine ⟨hm, he, ?_⟩
  intro F G H hF hG hH hle
  have h' := h _ _ _ (hF.translate (-p.1)) (hG.translate (-p.2))
    (hH.translate (-p.1 + -p.2)) (translated_tests hle _ _)
  rw [cost_translate] at h'
  rw [sum_integral_vadd hn hK hL hH.cont,
    integral_joint_vadd hn ⟨0,hK⟩ hF.cont, integral_joint_vadd hn ⟨0,hL⟩ hG.cont]
  simp only [ratio, prefactor, T_vadd, Selection.sum_translate, Z_vadd,
    coe_vadd, Measure.real, measure_vadd, v_vadd]
  exact h'

end Dar.Boundary
