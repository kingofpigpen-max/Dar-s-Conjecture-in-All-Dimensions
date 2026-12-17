module

public import Dar.PrekopaExhaust

@[expose] public section

/-!
# Passing the comparison to positive definite endpoint limits

At either endpoint, any smaller positive multiple of the limiting
operator is eventually a lower bound. Monotonicity and homogeneity
of the variational geometric mean then suffice.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Dar.Prekopa
open GeometricMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A B C : Operator E} {F G H : ℕ → Operator E}

theorem Definite.eventually_le (h : Definite A) (hf : Tendsto F atTop (𝓝 A)) {c : ℝ}
    (hc : c < 1) : ∀ᶠ i in atTop, ∀ x, c*⟪A x,x⟫ ≤ ⟪F i x,x⟫ := by
  let S := Metric.sphere (0:E) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let P := {p : Operator E × S | ⟪p.1 p.2.val,p.2.val⟫ ≤ c * ⟪A p.2.val,p.2.val⟫}
  have hp : IsClosed P := isClosed_le (by fun_prop) (by fun_prop)
  have ha : A ∉ Prod.fst '' P := by
    rintro ⟨⟨L,x⟩,hx,rfl⟩
    have h0 : x.val ≠ 0 := by
      intro he
      have h₀ := x.property
      simp [he,S] at h₀
    have ht := mul_lt_mul_of_pos_right hc (h _ h0)
    exact (ht.trans_eq (one_mul _)).not_ge hx
  have hopen := (isClosedMap_fst_of_compactSpace _ hp).isOpen_compl
  filter_upwards [hf.eventually (hopen.eventually_mem ha)] with i hi
  intro x
  by_cases hx : x = 0
  · simp [hx]
  let r := ‖x‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hx)
  have hs : r • x ∈ S := by
    rw [show S = Metric.sphere (0:E) 1 from rfl,Metric.mem_sphere,dist_zero_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  have he : c*⟪A (r • x),r • x⟫ < ⟪F i (r • x),r • x⟫ :=
    lt_of_not_ge fun hbad => hi ⟨(F i,⟨_,hs⟩),hbad,rfl⟩
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right] at he
  apply le_of_mul_le_mul_left _ (mul_pos hr hr)
  linarith only [he]

omit [FiniteDimensional ℝ E] in
theorem Definite.positive (h : Definite A) : GeometricMean.Positive (fun x => ⟪A x,x⟫) where
  nonneg x := by
    by_cases hx : x = 0
    · simp [hx]
    exact (h x hx).le
  zero := by simp

theorem limit_comparison (hA : Definite A) (hB : Definite B)
    (hf : Tendsto F atTop (𝓝 A)) (hg : Tendsto G atTop (𝓝 B)) (hh : Tendsto H atTop (𝓝 C))
    (hf' : ∀ i, Definite (F i)) (hg' : ∀ i, Definite (G i))
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (x : E)
    (he : ∀ i, mean p (fun z => ⟪F i z,z⟫) (fun z => ⟪G i z,z⟫) x ≤ ⟪H i x,x⟫) :
    mean p (fun z => ⟪A z,z⟫) (fun z => ⟪B z,z⟫) x ≤ ⟪C x,x⟫ := by
  have hl : Tendsto (fun i => ⟪H i x,x⟫) atTop (𝓝 ⟪C x,x⟫) :=
    (show Continuous (fun M : Operator E => ⟪M x,x⟫) from by fun_prop).continuousAt.tendsto.comp hh
  have hb (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) :
      c * mean p (fun z => ⟪A z,z⟫) (fun z => ⟪B z,z⟫) x ≤ ⟪C x,x⟫ := by
    rw [← homogeneous p hc]
    apply ge_of_tendsto hl
    filter_upwards [hA.eventually_le hf hc',hB.eventually_le hg hc'] with i hi hj
    have ha' : Positive (fun z => c*⟪A z,z⟫) :=
      ⟨fun z => mul_nonneg hc (hA.positive.nonneg z),by simp⟩
    have hb' : Positive (fun z => c*⟪B z,z⟫) :=
      ⟨fun z => mul_nonneg hc (hB.positive.nonneg z),by simp⟩
    exact (mono hp ha' hb' (hf' i).positive (hg' i).positive hi hj x).trans (he i)
  have ht : Tendsto (fun c : ℝ => c * mean p (fun z => ⟪A z,z⟫) (fun z => ⟪B z,z⟫) x)
      (𝓝[<] 1) (𝓝 (mean p (fun z => ⟪A z,z⟫) (fun z => ⟪B z,z⟫) x)) := by
    simpa only [one_mul,id_eq] using! (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Iio (1:ℝ)) (show Tendsto id (𝓝 (1:ℝ)) (𝓝 1) from tendsto_id)).mul_const
        (mean p (fun z => ⟪A z,z⟫) (fun z => ⟪B z,z⟫) x)
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with c hc hc'
  exact hb c (le_of_lt hc') hc

end Dar.Prekopa
