module

public import Dar.SectionMidpoint

@[expose] public section

/-!
# Uniform choice of the interpolation step

The endpoints need not lie in the ball of convergence. Their normalized
coordinates are bounded by comparison with the middle section. The same
step therefore works for every triple with the given comparison constants.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

namespace Dar.Sections

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D D' : Set X} {f g : X → ℝ} {G G' : X → X}
  {E : Submodule ℝ X} {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X}
  {α C c : ℝ}

namespace Contact

variable {Y : Type*} {p q r : Contact X Y} {B : Set Y}
variable {a b : Contact X Y} {t τ d : ℝ} {M : X ≃L[ℝ] X}

def Into (c : ℝ) (a p : Contact X Y) :=
  Fits c a.domain a.height p.domain p.height

def Between (B : Set Y) (p a b : Contact X Y) : Prop :=
  ∀ y ∈ B, a.point y ∈ a.domain ∧ b.point y ∈ b.domain ∧
    a.point y + b.point y = (2:ℝ) • p.point y ∧
    a.height (a.point y) + b.height (b.point y) = 2*p.height (p.point y)

def Interpolates (B : Set Y) (p a q : Contact X Y) (τ : ℝ) :=
  ∀ y ∈ B, q.point y = (1-τ) • p.point y + τ • a.point y

omit [FiniteDimensional ℝ X] in
theorem Between.symm (he : Between B p a b) : Between B p b a := by
  intro y hy
  obtain ⟨ha,hb,h₁,h₂⟩ := he y hy
  exact ⟨hb,ha,(add_comm _ _).trans h₁,(add_comm _ _).trans h₂⟩

theorem Between.enters (he : Between B p a b) (hp : Profile p.domain p.height p.gradient)
    (ha : Profile a.domain a.height a.gradient) (hb : Profile b.domain b.height b.gradient)
    (hfa : Into c a p) (hfb : Into c b p) (hc : 0 < c) (hc' : c ≤ 1)
    (hi : Interpolates B p a q τ) (ht : 0 < t) (ht' : t < α/8)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (hδ : τ * (12*C/c) < t/2)
    (hd : 0 < d) (hm : Round E (Q p.domain p.height 0 d) d α C M) :
    Enters (closedBall 0 (t/2)) (ball 0 t) B p q M := by
  intro y hy hx
  have hsmall := mem_closedBall_zero_iff.mp hx
  have hsmall' : ‖M.symm (p.point y)‖ ≤ α := by linarith
  have hQ := hm.inner _ hsmall'
  rw [M.apply_symm_apply,hp.mem_Q] at hQ
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he y hy
  have hsum : a.height (a.point y) + b.height (b.point y) ≤ 2*d := by
    rw [h₄]
    linarith [hQ.2.2,hp.nonneg hQ.2.1]
  have hv : M.symm (a.point y) + M.symm (b.point y) = (2:ℝ) • M.symm (p.point y) := by
    rw [← map_add,h₃,map_smul]
  obtain ⟨h₅,h₆⟩ := hfa _ h₁
  obtain ⟨h₇,h₈⟩ := hfb _ h₂
  have h₉ := h₆.trans (mul_le_of_le_one_left (ha.nonneg h₁) hc')
  have h₁₀ := h₈.trans (mul_le_of_le_one_left (hb.nonneg h₂) hc')
  have hbound : ‖M.symm (a.point y)‖ ≤ 12*C/c := hp.matched_bound hc hc' hd hm hsmall' hv
    (by rwa [M.apply_symm_apply]) (by rw [M.apply_symm_apply]; linarith [hb.nonneg h₂])
    (by rwa [M.apply_symm_apply]) (by rw [M.apply_symm_apply]; linarith [ha.nonneg h₁])
  rw [mem_ball_zero_iff,hi y hy,map_add,map_smul,map_smul]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hτ'),Real.norm_of_nonneg hτ]
  linarith [mul_le_of_le_one_left (norm_nonneg (M.symm (p.point y))) (sub_le_self 1 hτ),
    mul_le_mul_of_nonneg_left hbound hτ]

end Contact
end Dar.Sections
