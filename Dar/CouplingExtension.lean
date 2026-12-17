module

public import Dar.CouplingRepresentation

@[expose] public section

/-!
# Simultaneous realization of the test identities

The graph of the cost map carries the prescribed evaluation. Extend
this functional with the same sublinear bound. The graph construction
does not require injectivity of the cost map.
-/

open MeasureTheory Set
open scoped CompactlySupported

namespace Dar.Coupling

variable {Z : Type} [AddCommGroup Z] [Module ℝ Z]

theorem graph {V : Type} [AddCommGroup V] [Module ℝ V]
    (A : Z →ₗ[ℝ] V) (b : Z →ₗ[ℝ] ℝ) (p : V → ℝ) (h0 : p 0 = 0)
    (hc : ∀ c : ℝ, 0 < c → ∀ x, p (c • x) = c * p x)
    (ha : ∀ x y, p (x+y) ≤ p x + p y) (h : ∀ z, b z ≤ p (A z)) :
    ∃ F : V →ₗ[ℝ] ℝ, (∀ z, F (A z) = b z) ∧ ∀ v, F v ≤ p v := by
  let T : Z →ₗ[ℝ] V × Z := A.prod LinearMap.id
  let f : V × Z →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range T,(b.comp (LinearMap.snd ℝ V Z)).domRestrict (LinearMap.range T)⟩
  have hf : ∀ x : f.domain, f x ≤ p x.val.1 := by
    rintro ⟨_,z,rfl⟩
    exact h z
  obtain ⟨g,hg,hle⟩ := exists_extension_of_le_sublinear f (fun x => p x.1)
    (fun a h' x => hc a h' x.1) (fun x y => ha x.1 y.1) hf
  refine ⟨g.comp (LinearMap.inl ℝ V Z),?_,fun v => hle (v,0)⟩
  intro z
  have hz : g (0,z) = 0 := by
    refine le_antisymm ((hle (0,z)).trans_eq h0) ?_
    have hn : g (-(0,z)) ≤ 0 := (hle (-(0,z))).trans_eq (by simp [h0])
    rwa [map_neg,neg_nonpos] at hn
  have he : g (A z,z) = b z := hg ⟨T z,z,rfl⟩
  change g (A z,0) = b z
  rw [← he,show (A z,z) = (A z,0) + ((0,z) : V × Z) by simp,map_add,hz,add_zero]

variable {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]

theorem realize (τK τL : Measure X) [IsFiniteMeasure τK] [IsFiniteMeasure τL]
    (A : Z →ₗ[ℝ] Pair X × Pair X) (b : Z →ₗ[ℝ] ℝ)
    (h : ∀ z, b z ≤ upper τK (A z).1 + upper τL (A z).2) :
    ∃ πK πL πDK πDL : Measure (X × X),
      IsFiniteMeasure πK ∧ IsFiniteMeasure πL ∧ IsFiniteMeasure πDK ∧ IsFiniteMeasure πDL ∧
      πK.map Prod.snd + πDK.map Prod.snd ≤ τK ∧
      πL.map Prod.snd + πDL.map Prod.snd ≤ τL ∧
      ∀ z, ((∫ x, (A z).1.1 x ∂πK) + (∫ x, (A z).1.2 x ∂πDK)) +
        ((∫ x, (A z).2.1 x ∂πL) + (∫ x, (A z).2.2 x ∂πDL)) = b z := by
  let p (f : Pair X × Pair X) := upper τK f.1 + upper τL f.2
  have hc (c : ℝ) (hc : 0 < c) (f : Pair X × Pair X) : p (c • f) = c * p f := by
    simp only [p,Prod.smul_fst,Prod.smul_snd,upper_smul _ c hc,mul_add]
  have ha (f g : Pair X × Pair X) : p (f+g) ≤ p f + p g := by
    unfold p
    rw [add_add_add_comm (upper τK f.1)]
    exact add_le_add (upper_add τK _ _) (upper_add τL _ _)
  obtain ⟨F,hF,hp⟩ := graph A b p (by simp [p,upper_zero]) hc ha h
  obtain ⟨πK,πDK,hK,hDK,hbK,heK⟩ := represent τK (F.comp (LinearMap.inl ℝ _ _))
    (fun f => (hp (f,0)).trans_eq (by simp [p,upper_zero]))
  obtain ⟨πL,πDL,hL,hDL,hbL,heL⟩ := represent τL (F.comp (LinearMap.inr ℝ _ _))
    (fun f => (hp (0,f)).trans_eq (by simp [p,upper_zero]))
  refine ⟨πK,πL,πDK,πDL,hK,hL,hDK,hDL,hbK,hbL,fun z => ?_⟩
  rw [heK,heL,LinearMap.comp_apply,LinearMap.comp_apply,← map_add]
  simpa using hF z

end Dar.Coupling
