module

public import Dar.SectionMaximal
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Symmetric sections of a convex function

At an intersection of two quarter sections the center of the lower
one lies in a fixed enlargement of the other. Only convexity is used,
so the estimate is independent of the eccentricity of the sections.
-/

open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal

namespace Dar.Sections

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {D : Set X} {f : X → ℝ} {x y a b v : X} {h k : ℝ}

def Q (D : Set X) (f : X → ℝ) (x : X) (h : ℝ) :=
  {v | x+v ∈ D ∧ x-v ∈ D ∧ f (x+v) + f (x-v) ≤ 2*f x + h}

noncomputable def quarter (D : Set X) (f : X → ℝ) (x : X) (h : ℝ) :=
  x +ᵥ ((1/4:ℝ) • Q D f x h)

private theorem mix (hf : ConvexOn ℝ D f) {u v w : X} (hu : u ∈ D) (hv : v ∈ D)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (he : r+s=1) (hw : w = r • u + s • v) :
    w ∈ D ∧ f w ≤ r * f u + s * f v := by
  rw [hw]
  exact ⟨hf.1 hu hv hr hs he,hf.2 hu hv hr hs he⟩

theorem convex_Q (hf : ConvexOn ℝ D f) (x : X) (h : ℝ) : Convex ℝ (Q D f x h) := by
  rintro a ⟨ha,ha',ha''⟩ b ⟨hb,hb',hb''⟩ p q hp hq he
  have hm := mix hf ha hb hp hq he (w := x + (p • a+q • b))
    (by rw [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul])
  have hn := mix hf ha' hb' hp hq he (w := x - (p • a+q • b))
    (by rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul])
  refine ⟨hm.1,hn.1,?_⟩
  linarith only [hm.2,hn.2,mul_le_mul_of_nonneg_left ha'' hp,mul_le_mul_of_nonneg_left hb'' hq,
    congrArg (fun r => r * (2*f x + h)) he]

omit [NormedSpace ℝ X] in
theorem Q_neg (hv : v ∈ Q D f x h) : -v ∈ Q D f x h := by
  simpa only [Q,mem_ofPred_eq,← sub_eq_add_neg,sub_neg_eq_add,add_comm (f (x-v))] using
    (show x-v ∈ D ∧ x+v ∈ D ∧ f (x-v) + f (x+v) ≤ 2*f x + h from
      ⟨hv.2.1,hv.1,by rw [add_comm]; exact hv.2.2⟩)

private theorem shifted (hf : ConvexOn ℝ D f) (hx : x ∈ D)
    (ha : (4:ℝ) • a ∈ Q D f x h) :
    a ∈ Q D f x (h/4) ∧ a ∈ Q D f (x+a) (h/2) := by
  have h₁ := mix hf hx ha.1 (r := 3/4) (s := 1/4) (by norm_num) (by norm_num)
    (by norm_num) (w := x+a) (by module)
  have h₂ := mix hf hx ha.2.1 (r := 3/4) (s := 1/4) (by norm_num) (by norm_num)
    (by norm_num) (w := x-a) (by module)
  have h₃ := mix hf hx ha.1 (r := 1/2) (s := 1/2) (by norm_num) (by norm_num)
    (by norm_num) (w := x+a+a) (by module)
  have h₄ := mix hf h₁.1 ha.2.1 (r := 4/5) (s := 1/5) (by norm_num) (by norm_num)
    (by norm_num) (w := x) (by module)
  refine ⟨⟨h₁.1,h₂.1,?_⟩,⟨h₃.1,by simpa,?_⟩⟩
  · linarith only [h₁.2,h₂.2,ha.2.2]
  rw [add_sub_cancel_right]
  linarith only [h₃.2,h₄.2,ha.2.2]

private theorem move_back (hf : ConvexOn ℝ D f) (hb : b ∈ Q D f y (k/4))
    (ha : a ∈ Q D f (y+b) (h/2)) (hk : 0 < k) (hle : h ≤ 2*k) :
    (1/2:ℝ) • a ∈ Q D f y k := by
  have h₁ := mix hf hb.2.1 ha.1 (r := 1/2) (s := 1/2) (by norm_num) (by norm_num)
    (by norm_num) (w := y+(1/2:ℝ) • a) (by module)
  have h₂ := mix hf hb.2.1 ha.2.1 (r := 1/2) (s := 1/2) (by norm_num) (by norm_num)
    (by norm_num) (w := y-(1/2:ℝ) • a) (by module)
  exact ⟨h₁.1,h₂.1,by linarith only [h₁.2,h₂.2,hb.2.2,ha.2.2,hk,hle]⟩

theorem quarter_cover (hf : ConvexOn ℝ D f) (hx : x ∈ D) (hy : y ∈ D)
    (hk : 0 < k) (hi : (quarter D f x h ∩ quarter D f y k).Nonempty) (hle : h ≤ 2*k) :
    x ∈ y +ᵥ ((4:ℝ) • Q D f y k) := by
  obtain ⟨z,⟨a,⟨a',ha',ha⟩,ha₀⟩,⟨b,⟨b',hb',hb⟩,hb₀⟩⟩ := hi
  change x+a=z at ha₀
  change y+b=z at hb₀
  have h₁ := (shifted hf hx (a := a) (h := h) (by
    rw [← ha,smul_smul,show (4:ℝ)*(1/4)=1 by norm_num,one_smul]; exact ha')).2
  have h₂ := shifted hf hy (a := b) (h := k) (by
    rw [← hb,smul_smul,show (4:ℝ)*(1/4)=1 by norm_num,one_smul]; exact hb')
  rw [ha₀,← hb₀] at h₁
  have h₃ := Q_neg (move_back hf h₂.1 h₁ hk hle)
  have h₄ := move_back hf h₂.1 h₂.2 hk (by linarith)
  have hm := convex_Q hf y k h₄ h₃ (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨_,⟨_,hm,rfl⟩,?_⟩
  change y + (4:ℝ) • _ = x
  rw [show x = y+b-a by rw [hb₀,← ha₀,add_sub_cancel_right]]
  module

section
omit [NormedSpace ℝ X]

private def domain (D : Set X) (x : X) := {v | x+v ∈ D ∧ x-v ∈ D}

private theorem compact_domain (hd : IsCompact D) (x : X) : IsCompact (domain D x) := by
  have he : (fun v => x+v) ⁻¹' D = (fun y => y-x) '' D := by
    ext v
    exact ⟨fun hv => ⟨_,hv,by simp⟩,by
      rintro ⟨y,hy,rfl⟩; simpa [add_sub_cancel] using hy⟩
  change IsCompact ((fun v => x+v) ⁻¹' D ∩ (fun v => x-v) ⁻¹' D)
  rw [he]
  exact (hd.image (by fun_prop)).inter_right (hd.isClosed.preimage (by fun_prop))

private theorem lower_sum (hl : LowerSemicontinuousOn f D) (x : X) :
    LowerSemicontinuousOn (fun v => f (x+v) + f (x-v)) (domain D x) :=
  (hl.comp (t := domain D x) (g := fun v => x+v) (by fun_prop) (fun _ hv => hv.1)).add
    (hl.comp (t := domain D x) (g := fun v => x-v) (by fun_prop) (fun _ hv => hv.2))

theorem compact_Q (hd : IsCompact D) (hl : LowerSemicontinuousOn f D)
    (x : X) (h : ℝ) : IsCompact (Q D f x h) := by
  let C := domain D x
  have : CompactSpace C := isCompact_iff_compactSpace.mp (compact_domain hd x)
  have hc := (lowerSemicontinuous_restrict_iff.mpr (lower_sum hl x)).isClosed_preimage (2*f x+h)
  convert hc.isCompact.image (continuous_subtype_val (p := fun v => v ∈ C)) using 1
  ext v
  exact ⟨fun hv => ⟨⟨v,hv.1,hv.2.1⟩,hv.2.2,rfl⟩,by
    rintro ⟨w,hw,rfl⟩; exact ⟨w.property.1,w.property.2,hw⟩⟩

theorem shrink_Q (hd : IsCompact D) (hl : LowerSemicontinuousOn f D)
    (hx : ∀ v ≠ (0:X), x+v ∈ D → x-v ∈ D → 2*f x < f (x+v)+f (x-v))
    (W : Set X) (hw : W ∈ 𝓝 (0:X)) : ∀ᶠ h in 𝓝[>] (0:ℝ), Q D f x h ⊆ W := by
  let K := domain D x \ interior W
  have hk : IsCompact K := (compact_domain hd x).diff isOpen_interior
  rcases K.eq_empty_or_nonempty with he | he
  · filter_upwards with h v hv
    by_contra h'
    have hv' : v ∈ K := ⟨⟨hv.1,hv.2.1⟩,fun h => h' (interior_subset h)⟩
    simp [he] at hv'
  obtain ⟨v,hv,hm⟩ := LowerSemicontinuousOn.exists_isMinOn he hk
    ((lower_sum hl x).mono sdiff_subset)
  have h₀ : v ≠ 0 := fun he => hv.2 (he.symm ▸ mem_interior_iff_mem_nhds.mpr hw)
  have hh := sub_pos.mpr (hx v h₀ hv.1.1 hv.1.2)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)] with h hh' z hz
  by_contra h'
  have hc : f (x+v)+f (x-v) ≤ f (x+z)+f (x-z) :=
    hm (show z ∈ K from ⟨⟨hz.1,hz.2.1⟩,fun h => h' (interior_subset h)⟩)
  linarith only [hh',hc,hz.2.2]

end

variable [FiniteDimensional ℝ X]

theorem interior_Q (hf : ConvexOn ℝ D f) (hx : x ∈ interior D) (hh : 0 < h) :
    (0:X) ∈ interior (Q D f x h) := by
  have hc : ContinuousAt f x :=
    ((hf.subset interior_subset hf.1.interior).continuousOn isOpen_interior).continuousAt
      (isOpen_interior.mem_nhds hx)
  have h₁ : Tendsto (fun v => x+v) (𝓝 (0:X)) (𝓝 x) := by
    simpa using (show Continuous (fun v => x+v) by fun_prop).tendsto 0
  have h₂ : Tendsto (fun v => x-v) (𝓝 (0:X)) (𝓝 x) := by
    simpa using (show Continuous (fun v => x-v) by fun_prop).tendsto 0
  have hh' : f x + f x < 2*f x+h := by linarith
  apply mem_interior_iff_mem_nhds.mpr
  have hd := mem_interior_iff_mem_nhds.mp hx
  filter_upwards [h₁ hd,h₂ hd,((hc.tendsto.comp h₁).add (hc.tendsto.comp h₂))
    (gt_mem_nhds hh')] with v hv hw ha
  exact ⟨hv,hw,le_of_lt ha⟩

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

noncomputable def basis (hd : IsCompact D) (hf : ConvexOn ℝ D f) (hl : LowerSemicontinuousOn f D) :
    Family μ where
  centers := interior D
  cell := quarter D f
  large x h := x +ᵥ ((4:ℝ) • Q D f x h)
  factor := ENNReal.ofReal ((16:ℝ) ^ Module.finrank ℝ X)
  finite := ENNReal.ofReal_ne_top
  compact x _ h _ := ((compact_Q hd hl x h).smul _).vadd _
  inside x hx h hh := by
    rw [quarter,interior_vadd,interior_smul₀ (show (1/4:ℝ) ≠ 0 by norm_num)]
    exact ⟨_,⟨_,interior_Q hf hx hh.1,rfl⟩,by simp⟩
  bound x _ h _ := by
    rw [quarter,measure_vadd,measure_vadd,
      show (4:ℝ) • Q D f x h = (16:ℝ) • ((1/4:ℝ) • Q D f x h) by
        rw [smul_smul]; norm_num,
      Measure.addHaar_smul_of_nonneg μ (show (0:ℝ) ≤ 16 by norm_num)]
  cover _ hx _ _ _ hy _ hk hi hle :=
    quarter_cover hf (interior_subset hx) (interior_subset hy) hk.1 hi hle

theorem oscillation (hd : IsCompact D) (hf : ConvexOn ℝ D f) (hl : LowerSemicontinuousOn f D)
    {U : Set X} (hu : IsOpen U) (hud : U ⊆ D) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : X → V} (hg : LocallyIntegrableOn g U μ) :
    ∀ᵐ x ∂μ, x ∈ U →
      (∀ v ≠ (0:X), x+v ∈ D → x-v ∈ D → 2*f x < f (x+v)+f (x-v)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ),
        (∫ y in quarter D f x h, ‖g y - g x‖ ∂μ) ≤ ε * μ.real (quarter D f x h) := by
  filter_upwards [(basis μ hd hf hl).local_differentiation hu hg] with x hx hxU hstrict
  apply hx hxU (interior_maximal hud hu hxU)
  intro W hw
  have hm : (fun v => x + (1/4:ℝ) • v) ⁻¹' W ∈ 𝓝 (0:X) :=
    (show Continuous (fun v => x + (1/4:ℝ) • v) by fun_prop).continuousAt.preimage_mem_nhds
      (by simpa using hw)
  filter_upwards [shrink_Q hd hl hstrict _ hm] with h hh
  rintro _ ⟨a,⟨v,hv,rfl⟩,rfl⟩
  exact hh hv

/-- Differentiation on quarter sections at points of strict contact. -/
theorem differentiation (hd : IsCompact D) (hf : ConvexOn ℝ D f) (hl : LowerSemicontinuousOn f D)
    {U : Set X} (hu : IsOpen U) (hud : U ⊆ D) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : X → V} (hg : LocallyIntegrableOn g U μ) :
    ∀ᵐ x ∂μ, x ∈ U →
      (∀ v ≠ (0:X), x+v ∈ D → x-v ∈ D → 2*f x < f (x+v)+f (x-v)) →
      Tendsto (fun h => (μ.real (Q D f x h))⁻¹ *
        ∫ y in quarter D f x h, ‖g y - g x‖ ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  filter_upwards [oscillation μ hd hf hl hu hud hg] with x hx hxU hstrict
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hx hxU hstrict _ (half_pos hε),self_mem_nhdsWithin] with h hh hh'
  have hpos : 0 < μ.real (Q D f x h) :=
    ENNReal.toReal_pos ((isOpen_interior.measure_pos μ
      ⟨0,interior_Q hf (interior_maximal hud hu hxU) hh'⟩).trans_le
        (measure_mono interior_subset)).ne' (compact_Q hd hl x h).measure_lt_top.ne
  have hle : μ.real (quarter D f x h) ≤ μ.real (Q D f x h) := by
    unfold quarter
    rw [Measure.real_def,measure_vadd]
    apply measureReal_mono _ (compact_Q hd hl x h).measure_lt_top.ne
    rintro _ ⟨v,hv,rfl⟩
    have h₀ := interior_subset (interior_Q hf (interior_maximal hud hu hxU) hh')
    simpa only [smul_zero,add_zero] using convex_Q hf x h hv h₀ (a := 1/4) (b := 3/4)
      (by norm_num) (by norm_num) (by norm_num)
  rw [dist_zero_right,Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le)
    (integral_nonneg (fun _ => norm_nonneg _))),inv_mul_lt_iff₀ hpos]
  exact hh.trans_lt ((mul_le_mul_of_nonneg_left hle (half_pos hε).le).trans_lt
    (by rw [mul_comm _ ε]; exact mul_lt_mul_of_pos_right (half_lt_self hε) hpos))

end Dar.Sections
