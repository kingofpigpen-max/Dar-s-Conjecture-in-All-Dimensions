module

public import Dar.IndexTest
public import Dar.TangentStep
import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-!
# A homotopy on the whole sphere

On the closed superlevel the cap map and the tangent step have
positive scalar products with a common vector. At level zero this
vector is tangential. A cutoff avoids every failure of the two
conditions needed for a global homotopy.
-/

open Metric Set Filter Topology
open NormedSpace (normalize norm_smul_normalize normalize_eq_self_of_norm_eq_one norm_normalize)
open scoped RealInnerProductSpace

namespace Dar
open Difference

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "S" => sphere (0 : V) 1
variable {f : ↥(sphere (0 : V) 1) → ℝ} {G : C(↥(sphere (0 : V) 1),↥(sphere (0 : V) 1))} {W : C(↥(sphere (0 : V) 1),V)} {t : ℝ}

private noncomputable def blend (G : C(S,S)) (W : C(S,V)) (t : ℝ) (u : S) (b : ℝ) :=
  (1-b) • (G u).val + b • (u.val + t • W u)

private theorem blend_zero (G : C(S,S)) (W : C(S,V)) (t : ℝ) (u : S) :
    blend G W t u 0 = (G u).val := by simp [blend]

private theorem blend_one (G : C(S,S)) (W : C(S,V)) (t : ℝ) (u : S) :
    blend G W t u 1 = u.val + t • W u := by simp [blend]

private theorem usable (h : IndexTest f G W t) (u : S) (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1)
    (hu : 0 ≤ f u ∨ b = 0) :
    blend G W t u b ≠ 0 ∧ (f u ≤ 0 → ‖blend G W t u b‖ • u.val ≠ blend G W t u b) := by
  obtain ⟨z,hz,hG,hW⟩ := h u
  have hp : 0 < ⟪blend G W t u b,z⟫ := by
    rcases hu with hu | rfl
    · rw [blend,inner_add_left,real_inner_smul_left,real_inner_smul_left]
      rcases hb.1.eq_or_lt with he | hpos
      · rw [← he]; simpa
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hb.2) hG.le)
        (mul_pos hpos (hW hu))
    rwa [blend_zero]
  constructor
  · intro he
    rw [he,inner_zero_left] at hp
    exact hp.false
  intro hn he
  have hle : ⟪‖blend G W t u b‖ • u.val,z⟫ ≤ 0 := by
    rw [real_inner_smul_left,hz]
    exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hn
  rw [he] at hle
  exact hp.not_ge hle

variable [FiniteDimensional ℝ V]

private theorem cutoff (hf : Continuous f) (h : IndexTest f G W t) :
    ∃ g : C(S,ℝ), (∀ u, 0 ≤ f u → g u = 1) ∧
      ∀ u, ∀ b ∈ Icc (0 : ℝ) 1, blend G W t u (b*g u) ≠ 0 ∧
        (f u ≤ 0 → ‖blend G W t u (b*g u)‖ • u.val ≠ blend G W t u (b*g u)) := by
  let B (p : S × ↥(Icc (0 : ℝ) 1)) := blend G W t p.1 p.2.val
  let M := {p : S × ↥(Icc (0 : ℝ) 1) | B p = 0 ∨
    (f p.1 ≤ 0 ∧ ‖B p‖ • p.1.val = B p)}
  have hb : Continuous B := by unfold B blend; fun_prop
  have hm : IsClosed M := (isClosed_eq hb continuous_const).union
    ((isClosed_le (hf.comp continuous_fst) continuous_const).inter
      (isClosed_eq (hb.norm.smul (continuous_subtype_val.comp continuous_fst)) hb))
  have hd : Disjoint (Prod.fst '' M) {u | 0 ≤ f u} := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨u,b⟩,hbad,rfl⟩ hu
    have hok := usable h u b.val b.property (Or.inl hu)
    exact hbad.elim hok.1 (fun hh => hok.2 hh.1 hh.2)
  obtain ⟨g,h₀,h₁,hg⟩ := exists_continuous_zero_one_of_isClosed
    (hm.isCompact.image continuous_fst).isClosed (isClosed_le continuous_const hf) hd
  refine ⟨g,fun u hu => h₁ hu,?_⟩
  intro u b hbu
  have ht : b*g u ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hbu.1 (hg u).1,
    (mul_le_of_le_one_left (hg u).1 hbu.2).trans (hg u).2⟩
  by_cases hu : u ∈ Prod.fst '' M
  · exact usable h _ _ ht (Or.inr (by rw [show g u = 0 from h₀ hu,mul_zero]))
  have hn : (u,⟨b*g u,ht⟩) ∉ M := fun hh => hu ⟨_,hh,rfl⟩
  exact ⟨fun hz => hn (.inl hz),fun hs he => hn (.inr ⟨hs,he⟩)⟩

/-- Replace the map on a closed superlevel by the tangent step while
preserving the degree and excluding fixed points elsewhere. -/
theorem IndexTest.global_map (h : IndexTest f G W t) (hf : Continuous f)
    (ht : ∀ u : S, ⟪u.val,W u⟫ = 0) :
    ∃ H : C(S,S), G.Homotopic H ∧ (∀ u, 0 ≤ f u → H u = step W ht t u) ∧
      ∀ u, f u ≤ 0 → H u ≠ u := by
  obtain ⟨g,hg,hs⟩ := cutoff hf h
  let B (p : ↥(Icc (0 : ℝ) 1) × S) := blend G W t p.2 (p.1.val*g p.2)
  have hb : Continuous B := by unfold B blend; fun_prop
  have hn (p) : B p ≠ 0 := (hs p.2 p.1.val p.1.property).1
  let L : C(↥(Icc (0 : ℝ) 1) × S,S) :=
    ⟨fun p => ⟨normalize (B p),mem_sphere_zero_iff_norm.mpr (norm_normalize (hn p))⟩,
      ((hb.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (hn p))).smul hb).subtype_mk _⟩
  let H : C(S,S) := ⟨fun u => L (1,u),L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨H,⟨{toFun := L,continuous_toFun := L.continuous,map_zero_left := ?_, map_one_left := fun _ => rfl}⟩,?_,?_⟩
  · intro u
    apply Subtype.ext
    change normalize (B (0,u)) = (G u).val
    simp only [B,show (0 : ↥(Icc (0 : ℝ) 1)).val = 0 from rfl,zero_mul,blend_zero]
    exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp (G u).property)
  · intro u hu
    apply Subtype.ext
    change normalize (B (1,u)) = _
    simp only [B,show (1 : ↥(Icc (0 : ℝ) 1)).val = 1 from rfl,hg u hu,one_mul,blend_one,step_val]
  intro u hu he
  have hy : normalize (B (1,u)) = u.val := congrArg Subtype.val he
  apply (hs u 1 ⟨zero_le_one,le_rfl⟩).2 hu
  change ‖B (1,u)‖ • u.val = B (1,u)
  rw [← hy,norm_smul_normalize]

end Dar
