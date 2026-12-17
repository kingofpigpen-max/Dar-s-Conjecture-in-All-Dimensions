module

public import Dar.LimitDirection

@[expose] public section

/-!
# A simultaneous test for the two sphere maps

A limiting displacement need not be a displacement of nearby faces.
Correcting just its normal component preserves both strict inequalities
near the boundary. This permits the volume fraction and the time step
to tend to zero together.
-/

open Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace Dar

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "S" => sphere (0 : V) 1

def IndexTest (f : S → ℝ) (G : C(S,S)) (W : C(S,V)) (t : ℝ) : Prop :=
  ∀ u : S, ∃ z : V, ⟪u.val,z⟫ = f u ∧ 0 < ⟪(G u).val,z⟫ ∧
    (0 ≤ f u → 0 < ⟪u.val + t • W u,z⟫)

private theorem adjust_normal {f : S → ℝ} (hf : Continuous f)
    (W : C(S,V)) {u v : S} {z : V} (hz : ⟪u.val,z⟫ = f u)
    (hv : 0 < ⟪v.val,z⟫) (hW : f u = 0 → 0 < ⟪W u,z⟫)
    {x y : ℕ → S} {t : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v))
    (ht : Tendsto t atTop (𝓝 0)) (ht' : ∀ i, 0 < t i) :
    ∀ᶠ i in atTop, ∃ d : V, ⟪(x i).val,d⟫ = f (x i) ∧ 0 < ⟪(y i).val,d⟫ ∧
      (0 ≤ f (x i) → 0 < ⟪(x i).val + t i • W (x i),d⟫) := by
  let d (i : ℕ) := z + (f (x i)-⟪(x i).val,z⟫) • (x i).val
  have he (i) : ⟪(x i).val,d i⟫ = f (x i) := by
    unfold d
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp (x i).property]
    ring
  have ha := (continuous_subtype_val.tendsto _).comp hx
  have hb := (continuous_subtype_val.tendsto _).comp hy
  have hc := (hf.tendsto _).comp hx
  have hw := (W.continuous.tendsto _).comp hx
  have hd : Tendsto d atTop (𝓝 z) := by
    have hm : Tendsto (fun i => f (x i)-⟪(x i).val,z⟫) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,hz,sub_self] using (hc.sub (ha.inner (tendsto_const_nhds (x := z)) (𝕜 := ℝ)))
    simpa only [d,Function.comp_apply,zero_smul,add_zero] using (tendsto_const_nhds (x := z)).add (hm.smul ha)
  have hgood : ∀ᶠ i in atTop, 0 ≤ f (x i) → 0 < ⟪(x i).val + t i • W (x i),d i⟫ := by
    rcases lt_trichotomy (f u) 0 with hn | hn | hn
    · filter_upwards [hc.eventually (gt_mem_nhds hn)] with i hi h
      exact (hi.not_ge h).elim
    · filter_upwards [(hw.inner hd (𝕜 := ℝ)).eventually (lt_mem_nhds (hW hn))] with i hi h
      rw [inner_add_left,real_inner_smul_left,he]
      exact add_pos_of_nonneg_of_pos h (mul_pos (ht' i) hi)
    · have hs : Tendsto (fun i => (x i).val + t i • W (x i)) atTop (𝓝 u.val) := by
        simpa only [d,Function.comp_apply,zero_smul,add_zero] using ha.add (ht.smul hw)
      filter_upwards [(hs.inner hd (𝕜 := ℝ)).eventually (lt_mem_nhds (hn.trans_eq hz.symm))]
        with i hi _
      exact hi
  filter_upwards [(hb.inner hd (𝕜 := ℝ)).eventually (lt_mem_nhds hv),hgood] with i hi hi'
  exact ⟨d i,he i,hi,hi'⟩

variable [FiniteDimensional ℝ V]

theorem exists_index_test {f : S → ℝ} (hf : Continuous f)
    (G : Ioo (0 : ℝ) 1 → C(S,S)) (W : C(S,V))
    (h : ∀ (x : ℕ → S) (p : ℕ → Ioo (0 : ℝ) 1) (u v : S),
      Tendsto x atTop (𝓝 u) → Tendsto (fun i => (p i).val) atTop (𝓝 0) →
      Tendsto (fun i => G (p i) (x i)) atTop (𝓝 v) →
      ∃ z : V, ⟪u.val,z⟫ = f u ∧ 0 < ⟪v.val,z⟫ ∧ (f u = 0 → 0 < ⟪W u,z⟫))
    {s : ℝ} (hs : 0 < s) :
    ∃ p : Ioo (0 : ℝ) 1, p.val ≤ s ∧ IndexTest f (G p) W p.val := by
  by_contra! hn
  let t (i : ℕ) := 1 / (((i+1:ℕ):ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  let p (i : ℕ) : Ioo (0 : ℝ) 1 := ⟨min (t i) s,lt_min (by unfold t; positivity) hs,
    lt_of_le_of_lt (min_le_left _ _) (by unfold t; apply (div_lt_one (by positivity : 0 < ((i+1:ℕ):ℝ)+1)).mpr; push_cast; linarith)⟩
  have hp : Tendsto (fun i => (p i).val) atTop (𝓝 0) :=
    squeeze_zero (fun i => (p i).property.1.le) (fun i => min_le_left _ _) ht
  have hbad (i : ℕ) := hn (p i) (min_le_right _ _)
  unfold IndexTest at hbad
  choose x hx using fun i => not_forall.mp (hbad i)
  obtain ⟨⟨u,v⟩,_,φ,hφ,hh⟩ := isCompact_univ.tendsto_subseq
    (x := fun i => (x i,G (p i) (x i))) (fun _ => mem_univ _)
  rw [nhds_prod_eq] at hh
  obtain ⟨z,hz,hv,hW⟩ := h (x ∘ φ) (p ∘ φ) u v hh.fst (hp.comp hφ.tendsto_atTop) hh.snd
  have he := adjust_normal hf W (x := x ∘ φ) (y := fun i => G (p (φ i)) (x (φ i))) hz hv hW
    hh.fst hh.snd (hp.comp hφ.tendsto_atTop) (fun i => (p (φ i)).property.1)
  obtain ⟨i,hi⟩ := he.exists
  exact hx (φ i) hi

end Dar
