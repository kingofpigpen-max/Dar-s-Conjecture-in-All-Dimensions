module

public import Dar.PrekopaPath

@[expose] public section

/-!
# Geometric mean comparison along a segment

The least ratio to a strict comparison path is attained on the
product of the segment with the unit sphere. An interior minimum
is excluded by the second derivative test. Letting the strictness
parameter tend to zero gives the weighted geometric mean.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Dar.Prekopa.PositivePath

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {J J' J'' : ℝ → V →L[ℝ] V} (h : PositivePath J J' J'')
  {ι : Type*} [Fintype ι] {T : V →ₗ[ℝ] EuclideanSpace ℝ ι} {a b : ι → ℝ}

omit [FiniteDimensional ℝ V] in
private theorem normalized_mem {x : V} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : V) 1 := by
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

omit [FiniteDimensional ℝ V] in
private theorem pos_entries (hT : Function.Surjective T) {f : V → ℝ}
    (hf : ∀ x, x ≠ 0 → 0 < f x) (he : ∀ x, f x = ∑ i, (T x i)^2*a i) (i) :
    0 < a i := by
  classical
  obtain ⟨x,hx⟩ := hT (WithLp.toLp 2 (fun j => if j = i then 1 else 0))
  have hne : x ≠ 0 := by
    intro h
    have hh := congrArg (fun y => y i) hx
    simp [h] at hh
  have hp := hf x hne
  rw [he,hx,Finset.sum_eq_single i] at hp
  · simpa using hp
  · intro j _ hj
    simp [hj]
  · simp

include h

theorem comparison {ε : ℝ} (hε : 0 < ε) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hl : ∀ x, ⟪J 0 x,x⟫ = ∑ i, (T x i)^2*a i)
    (hr : ∀ x, ⟪J 1 x,x⟫ = ∑ i, (T x i)^2*b i)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (x : V) :
    barrier T a b ε p x ≤ ⟪J p x,x⟫ := by
  by_cases hx : x = 0
  · simp [hx,barrier]
  have hT (y : V) (hy : y ≠ 0) : T y ≠ 0 := by
    intro he
    have h0 := h.definite 0 ⟨le_rfl,zero_le_one⟩ y hy
    simp [hl y,he] at h0
  let S := Icc (0:ℝ) 1 ×ˢ Metric.sphere (0:V) 1
  let f := fun z : ℝ × V => ⟪J z.1 z.2,z.2⟫ / barrier T a b ε z.1 z.2
  have hne {z : ℝ × V} (hz : z ∈ S) : z.2 ≠ 0 := by
    intro he
    have hh := hz.2
    simp [he] at hh
  have hf : ContinuousOn f S := by
    have hj : ContinuousOn (fun z : ℝ × V => J z.1) S :=
      h.continuous.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have hb' := (barrier_continuous T a b).comp (show Continuous
      (fun z : ℝ × V => (ε,z)) from continuous_const.prodMk continuous_id)
    exact ((hj.clm_apply continuous_snd.continuousOn).inner continuous_snd.continuousOn).div
      hb'.continuousOn (fun z hz => (barrier_pos T a b ε z.1 (hT _ (hne hz))).ne')
  obtain ⟨z,hz,hmin⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : V) 1)).exists_isMinOn
    ⟨(p,_),hp,normalized_mem hx⟩ hf
  have hz' := hT _ (hne hz)
  have hpos := barrier_pos T a b ε z.1 hz'
  have h0 : 0 < f z := div_pos (h.definite z.1 hz.1 _ (hne hz)) hpos
  have he : f z * barrier T a b ε z.1 z.2 = ⟪J z.1 z.2,z.2⟫ :=
    div_mul_cancel₀ _ hpos.ne'
  have hall (s) (hs : s ∈ Icc (0:ℝ) 1) (y : V) :
      f z * barrier T a b ε s y ≤ ⟪J s y,y⟫ := by
    by_cases hy : y = 0
    · simp [hy,barrier]
    have hh : f z ≤ ⟪J s (‖y‖⁻¹ • y),‖y‖⁻¹ • y⟫ / barrier T a b ε s (‖y‖⁻¹ • y) :=
      hmin (a := (s,‖y‖⁻¹ • y)) ⟨hs,normalized_mem hy⟩
    have ht : ‖y‖⁻¹ • y ≠ 0 := smul_ne_zero (by positivity) hy
    have hm := (le_div_iff₀ (barrier_pos T a b ε s (hT _ ht))).mp hh
    rw [barrier_scale,map_smul,real_inner_smul_left,real_inner_smul_right,mul_left_comm,
      ← mul_assoc ‖y‖⁻¹ ‖y‖⁻¹,← sq] at hm
    exact le_of_mul_le_mul_left hm (by positivity)
  have h1 : 1 ≤ f z := by
    by_contra! hf'
    have ht : barrier T a b ε z.1 z.2 ≠ ⟪J z.1 z.2,z.2⟫ :=
      ((mul_lt_mul_of_pos_right hf' hpos).trans_eq (one_mul _)).ne.symm.trans_eq he
    rcases hz.1.1.eq_or_lt with hh|hh
    · exact ht (by rw [← hh,barrier_left T a b ha,hl])
    rcases hz.1.2.eq_or_lt with hi|hi
    · exact ht (by rw [hi,barrier_right T a b hb,hr])
    exact h.no_touch hε h0 ⟨hh,hi⟩ hz' hall he
  exact (le_mul_of_one_le_left (barrier_pos T a b ε p (hT x hx)).le h1).trans (hall p hp x)

theorem segment {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (x : V) :
    GeometricMean.mean p (fun y => ⟪J 0 y,y⟫) (fun y => ⟪J 1 y,y⟫) x ≤ ⟪J p x,x⟫ := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨n,T,a,b,hT,ha,hb,hl,hr⟩ := GeometricMean.simultaneous
    (h.positive 0 h0).toLinearMap (h.positive 1 h1).toLinearMap
  have ha' := pos_entries hT (h.definite 0 h0) hl
  have hb' := pos_entries hT (h.definite 1 h1) hr
  erw [GeometricMean.diagonal_euclidean hp T hT ha hb hl hr,← barrier_zero T a b ha' hb']
  have hc : Continuous (fun ε => barrier T a b ε p x) :=
    (barrier_continuous T a b).comp (show Continuous (fun ε : ℝ => (ε,p,x)) from continuous_id.prodMk continuous_const)
  apply le_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h.comparison hε ha' hb' hl hr (Ioo_subset_Icc_self hp) x

end Dar.Prekopa.PositivePath
