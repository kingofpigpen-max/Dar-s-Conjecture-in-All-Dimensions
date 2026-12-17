module

public import Dar.SectionUniform
public import Dar.SectionCauchy

@[expose] public section

/-!
# Subdivision of a segment

Every center and step in the argument is rational. This allows
the differentiability statements for the sections to be imposed
simultaneously outside a single null set.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Dar.Sections

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem midpoint_double {a b c d e : V}
    (hb : b = midpoint ℝ a c) (hc : c = midpoint ℝ b d) (hd : d = midpoint ℝ c e) :
    c = midpoint ℝ a e := by
  rw [hb,hd] at hc
  simp only [midpoint_eq_smul_add,invOf_eq_inv] at hc ⊢
  calc
    c = (2:ℝ) • c - c := by module
    _ = (2:ℝ) • ((2:ℝ)⁻¹ • ((2:ℝ)⁻¹ • (a+c) + (2:ℝ)⁻¹ • (c+e))) - c := by
      exact congrArg (fun x => (2:ℝ) • x - c) hc
    _ = _ := by module

theorem midpoint_subdivision {f : ℚ → V} {δ : ℝ} (hd : 0 < δ)
    (hm : ∀ x ∈ Icc (0:ℚ) 1, ∀ h : ℚ, 0 < h → (h:ℝ) < δ →
      f x = midpoint ℝ (f (x-h)) (f (x+h))) :
    f (1/2) = midpoint ℝ (f 0) (f 1) := by
  have step (n : ℕ) : ∀ x h : ℚ, 0 ≤ x-h → x+h ≤ 1 → 0 < h → (h:ℝ) < 2^n*δ →
      f x = midpoint ℝ (f (x-h)) (f (x+h)) := by
    induction n with
    | zero =>
      intro x h ha hb hh ht
      exact hm x ⟨by linarith,by linarith⟩ h hh (by simpa using ht)
    | succ n ih =>
      intro x h ha hb hh ht
      rw [pow_succ] at ht
      have hv : ((h/2:ℚ):ℝ) < 2^n*δ := by push_cast; linarith
      have h₁ := ih (x-h/2) (h/2) (by linarith) (by linarith) (by linarith) hv
      have h₂ := ih x (h/2) (by linarith) (by linarith) (by linarith) hv
      have h₃ := ih (x+h/2) (h/2) (by linarith) (by linarith) (by linarith) hv
      rw [sub_add_cancel,show x-h/2-h/2 = x-h by ring] at h₁
      rw [add_sub_cancel_right,show x+h/2+h/2 = x+h by ring] at h₃
      exact midpoint_double h₁ h₂ h₃
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((1/2:ℝ)/δ) (show (1:ℝ)<2 by norm_num)
  have h := step n (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; exact (div_lt_iff₀ hd).mp hn)
  norm_num at h
  exact h

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

namespace Contact

def extended (ρ : ℚ) := Icc (-ρ) (1+ρ)

theorem segment_inverse {E : Submodule ℝ X} {P : ℚ → Contact X Y} {ρ : ℚ} (hρ : 0 < ρ)
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hf : ∀ x ∈ extended ρ, ∀ y ∈ extended ρ, Into c (P x) (P y))
    (hr : ∀ x ∈ extended ρ, Regular (P x) E)
    (hp : ∀ v ∈ E, v ≠ (0:X) → 0 < ⟪fderiv ℝ (P 0).gradient 0 v,v⟫)
    (ht : ∀ x ∈ Icc (0:ℚ) 1, ∀ h ∈ Ioo (0:ℚ) ρ, ∃ B : Set Y,
      Dense (P x) B ∧ Aligned B E (P x) (P (x-h)) (P (x+h)) ∧
      Compare B (P x).point (P (x-h)).point ∧ Compare B (P x).point (P (x+h)).point ∧
      Between B (P x) (P (x-ρ)) (P (x+ρ)) ∧
      Interpolates B (P x) (P (x-ρ)) (P (x-h)) ((h:ℝ)/ρ) ∧
      Interpolates B (P x) (P (x+ρ)) (P (x+h)) ((h:ℝ)/ρ)) :
    ((P (1/2)).block E).inverse = midpoint ℝ ((P 0).block E).inverse ((P 1).block E).inverse := by
  let T := P '' extended ρ
  have he : ∀ p ∈ T, ∀ q ∈ T, Into c p q := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact hf x hx y hy
  have hm : ∀ p ∈ T, Regular p E := by
    rintro _ ⟨x,hx,rfl⟩
    exact hr x hx
  have hm' (x : ℚ) (hx : -ρ ≤ x) (hy : x ≤ 1+ρ) : P x ∈ T := ⟨x,⟨hx,hy⟩,rfl⟩
  obtain ⟨δ,hδ,hd⟩ := uniform_midpoint (Ultrafilter.of_le (𝓝[>] (0:ℝ)))
    (cauchyLaw X _) hc hc' he hm (hm' 0 (by linarith) (by linarith)) hp
  have hρ' : (0:ℝ) < ρ := by exact_mod_cast hρ
  apply midpoint_subdivision (f:=fun x => ((P x).block E).inverse)
    (δ:=min (ρ:ℝ) (δ*ρ)) (by positivity)
  intro x hx h hh hh'
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hl',hs⟩ := lt_min_iff.mp hh'
  have he' : h < ρ := by exact_mod_cast hl'
  obtain ⟨B,hD,hA,hv,hw,hb,h₁,h₂⟩ := ht x ⟨hx₁,hx₂⟩ h ⟨hh,he'⟩
  exact hd (h/ρ) ⟨by positivity,(div_lt_iff₀ hρ').mpr hs⟩
    (hm' (x-ρ) (by linarith) (by linarith)) (hm' (x+ρ) (by linarith) (by linarith))
    (hm' x (by linarith) (by linarith)) (hm' (x-h) (by linarith) (by linarith))
    (hm' (x+h) (by linarith) (by linarith)) B hD hA hv hw hb h₁ h₂

end Contact
end Dar.Sections
