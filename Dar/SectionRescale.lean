module

public import Dar.SectionProfile

@[expose] public section

/-!
# Rescaling on an infinite strip

The horizontal coordinates have scale exactly the square root of the
height. The other coordinates are controlled by the normalizing map.
Every bounded part of the strip fits in the quarter section after a
fixed enlargement of the height.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal

namespace Dar.Sections

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D : Set X} {f : X → ℝ} {G : X → X} {E : Submodule ℝ X}
  {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X} {α C : ℝ}

def strip (E : Submodule ℝ X) (α : ℝ) :=
  {x | ‖Eᗮ.orthogonalProjectionOnto x‖ < α/8}

theorem open_strip (E : Submodule ℝ X) (α : ℝ) : IsOpen (strip E α) :=
  isOpen_lt Eᗮ.orthogonalProjectionOnto.continuous.norm continuous_const

theorem convex_strip (E : Submodule ℝ X) (α : ℝ) : Convex ℝ (strip E α) := by
  intro x hx y hy a b ha hb he
  let P := Eᗮ.orthogonalProjectionOnto
  change ‖P x‖ < α/8 at hx
  change ‖P y‖ < α/8 at hy
  change ‖P (a • x + b • y)‖ < α/8
  rw [map_add,map_smul,map_smul]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  rcases ha.eq_or_lt with ha' | ha'
  · rw [← ha',zero_mul,zero_add,show b=1 by linarith,one_mul]
    exact hy
  nlinarith only [mul_lt_mul_of_pos_left hx ha',mul_le_mul_of_nonneg_left hy.le hb,
    congrArg (fun t => t * (α/8)) he]

theorem mem_strip_add {x : X} (hx : x ∈ strip E α) (v : E) : x+v.val ∈ strip E α := by
  change ‖Eᗮ.orthogonalProjectionOnto (x+v.val)‖ < _
  rw [map_add,Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
    (Submodule.le_orthogonal_orthogonal _ v.property),add_zero]
  exact hx

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
theorem Q_mono (x : X) {a b : ℝ} (hab : a ≤ b) : Q D f x a ⊆ Q D f x b :=
  fun _ hv => ⟨hv.1,hv.2.1,hv.2.2.trans (by gcongr)⟩

theorem Profile.mem_Q (p : Profile D f G) {x : X} {t : ℝ} :
    x ∈ Q D f 0 t ↔ x ∈ D ∧ -x ∈ D ∧ f x + f (-x) ≤ t := by
  simp only [Q,mem_ofPred_eq,zero_add,zero_sub,p.zero,mul_zero]

theorem Profile.scale_Q (p : Profile D f G) {a t : ℝ} (ha : 1 ≤ a) {x : X}
    (hx : x ∈ Q D f 0 (a*t)) : a⁻¹ • x ∈ Q D f 0 t := by
  have h₀ : 0 < a := zero_lt_one.trans_le ha
  have hm {x : X} (hx : x ∈ D) :
      a⁻¹ • x ∈ D ∧ f (a⁻¹ • x) ≤ a⁻¹ * f x := by
    have he := sub_nonneg.mpr (inv_le_one_of_one_le₀ ha)
    have hz := interior_subset p.inside
    refine ⟨?_,?_⟩
    · simpa only [smul_zero,add_zero] using p.convex.1 hx hz (inv_pos.mpr h₀).le he (add_sub_cancel _ _)
    simpa only [smul_zero,add_zero,p.zero,smul_eq_mul,mul_zero] using
      p.convex.2 hx hz (inv_pos.mpr h₀).le he (add_sub_cancel _ _)
  obtain ⟨hx,hy,hxy⟩ := p.mem_Q.mp hx
  rw [p.mem_Q,← smul_neg]
  refine ⟨(hm hx).1,(hm hy).1,((add_le_add (hm hx).2 (hm hy).2).trans ?_)⟩
  rwa [← mul_add,inv_mul_le_iff₀ h₀]

structure Scale (l : Filter ι) (E : Submodule ℝ X) (D : Set X) (f : X → ℝ) (G : X → X)
    (h : ι → ℝ) (L : ι → X ≃L[ℝ] X) (α C : ℝ) : Prop where
  profile : Profile D f G
  small : Tendsto h l (𝓝[>] 0)
  inner : 0 < α
  outer : 0 < C
  round : ∀ᶠ i in l, Round E (Q D f 0 (h i)) (h i) α C (L i)

noncomputable def potential (f : X → ℝ) (h : ι → ℝ) (L : ι → X ≃L[ℝ] X) (i : ι) (x : X) :=
  (h i)⁻¹ * f (L i x)

noncomputable def horizontal (E : Submodule ℝ X) (G : X → X) (h : ι → ℝ)
    (L : ι → X ≃L[ℝ] X) (i : ι) (x : X) :=
  (Real.sqrt (h i))⁻¹ • E.orthogonalProjectionOnto (G (L i x))

namespace Scale

variable (s : Scale l E D f G h L α C)
include s

theorem pos : ∀ᶠ i in l, 0 < h i := (tendsto_nhdsWithin_iff.mp s.small).2

theorem shrink (M : ℝ) (hM : 0 < M) (W : Set X) (hw : W ∈ 𝓝 (0:X)) :
    ∀ᶠ i in l, ∀ x : X, ‖x‖ ≤ M → L i x ∈ W := by
  have hα := s.inner
  let a := α/M
  have ha : 0 < a := div_pos hα hM
  have hm : (fun x : X => a⁻¹ • x) ⁻¹' W ∈ 𝓝 (0:X) :=
    (show Continuous (fun x : X => a⁻¹ • x) by fun_prop).continuousAt.preimage_mem_nhds
      (by simpa using hw)
  filter_upwards [s.round,s.small.eventually (s.profile.shrink _ hm)] with i hi hi' x hx
  have ht : ‖a • x‖ ≤ α := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left hx ha.le).trans_eq (div_mul_cancel₀ _ hM.ne')
  have he : a⁻¹ • L i (a • x) ∈ W := hi' (hi.inner _ ht)
  rwa [map_smul,inv_smul_smul₀ ha.ne'] at he

theorem fit (M : ℝ) (hM : 0 < M) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ᶠ i in l, ∀ z ∈ strip E α, ‖z‖ ≤ M →
      (4:ℝ) • L i z ∈ Q D f 0 (a*h i) := by
  obtain ⟨R,hR,hu⟩ := s.profile.upper
  let a := max 1 (2*R*(8*M)^2)
  have ha : 1 ≤ a := le_max_left _ _
  refine ⟨a,ha,?_⟩
  filter_upwards [s.round,s.pos,s.shrink (8*M) (by positivity) _ hu] with i hi hh him z hz hzm
  let y := E.starProjection z
  let w := Eᗮ.starProjection z
  have he : y+w=z := Submodule.starProjection_add_starProjection_orthogonal _
  have hw : ‖w‖ < α/8 := hz
  have hv := hi.inner ((8:ℝ) • w) (by rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]; linarith)
  have hv' := Q_mono (0:X) (show h i ≤ a*h i by nlinarith) hv
  have hy : ‖(8:ℝ) • y‖ ≤ 8*M := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
    exact mul_le_mul_of_nonneg_left ((E.norm_starProjection_apply_le z).trans hzm) (by norm_num)
  have h₁ := him _ hy
  have h₂ := him (-((8:ℝ) • y)) (by rwa [norm_neg])
  rw [map_neg] at h₂
  have h₃ : ‖L i ((8:ℝ) • y)‖^2 ≤ h i * (8*M)^2 := by
    rw [hi.horizontal _ (E.smul_mem _ (E.starProjection_apply_mem z)),norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hh.le]
    gcongr
  have h₄ : L i ((8:ℝ) • y) ∈ Q D f 0 (a*h i) := by
    rw [s.profile.mem_Q]
    have ht := h₂.2
    rw [norm_neg] at ht
    refine ⟨h₁.1,h₂.1,?_⟩
    linarith only [h₁.2,ht,mul_le_mul_of_nonneg_left h₃ hR.le,
      mul_le_mul_of_nonneg_right (show 2*R*(8*M)^2 ≤ a from le_max_right _ _) hh.le]
  have hm := convex_Q s.profile.convex 0 (a*h i) h₄ hv' (a := 1/2) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [← he,map_add]
  rw [map_smul,map_smul] at hm
  convert hm using 1
  module

theorem bounded (M : ℝ) (hM : 0 < M) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ᶠ i in l, ∀ z ∈ strip E α, ‖z‖ ≤ M →
      L i z ∈ D ∧ potential f h L i z ∈ Icc (0:ℝ) a := by
  obtain ⟨a,ha,hf⟩ := s.fit M hM
  refine ⟨a,ha,?_⟩
  filter_upwards [hf,s.pos] with i hi hh z hz hz'
  have hv := hi z hz hz'
  have h₀ : (0:X) ∈ Q D f 0 (a*h i) :=
    interior_subset (interior_Q s.profile.convex s.profile.inside (mul_pos (zero_lt_one.trans_le ha) hh))
  have ht := (convex_Q s.profile.convex _ _).smul_mem_of_zero_mem h₀ hv
    (show (1/4:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)
  rw [smul_smul,show (1/4:ℝ)*4=1 by norm_num,one_smul,s.profile.mem_Q] at ht
  refine ⟨ht.1,mul_nonneg (inv_pos.mpr hh).le (s.profile.nonneg ht.1),?_⟩
  rw [potential,inv_mul_le_iff₀ hh,mul_comm]
  exact (le_add_of_nonneg_right (s.profile.nonneg ht.2.1)).trans ht.2.2

end Scale
end Dar.Sections
