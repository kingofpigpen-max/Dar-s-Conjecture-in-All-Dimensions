module

public import Dar.GraphSelection

@[expose] public section

/-!
# Countable selection by rank and density ratio
-/

open Set ConvexBody Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary.Chart
open Competitor Sections

variable {n j : ℕ} [NeZero j] {F : Frame n j} {K L Y : ConvexBody (E n)}
  {s : ℝ} {u v : U n} {x y z o : ℝ × F.Vᗮ}
  {B : ℝ × F.Vᗮ → E j →L[ℝ] E j}

variable {D A : Set (U n)} {δ : ℝ} {η : Measure (U n)}
  {f : U n × (ℝ × F.Vᗮ) → ℝ} {a b : ℝ × F.Vᗮ}

namespace Site

private theorem clean {P : U n → Prop} (h : ∀ᵐ u ∂η, P u) :
    ∃ W : Set (U n), MeasurableSet W ∧ (∀ᵐ u ∂η, u ∈ W) ∧ ∀ u ∈ W, P u := by
  obtain ⟨N,hs,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  exact ⟨Nᶜ,hm.compl,ae_iff.mpr (by simpa),fun u hu => of_not_not fun hh => hu (hs hh)⟩

set_option maxHeartbeats 700000 in
theorem data (h : Site F K L A δ) (hj : 2 ≤ j) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hf : Law F K L A η 0 f) (ht : Traces F K L A η f)
    (hz : AtParameter F K L A η f z) (hx : AtParameter F K L A η f x)
    (hy : AtParameter F K L A η f y) (a b : ℝ × F.Vᗮ) :
    ∀ᵐ u ∂η, u ∈ A → (∀ t ∈ F.domain K L u, 0 < f (u,t)) →
      z ∈ F.domain K L u → x ∈ F.domain K L u → y ∈ F.domain K L u →
      a ∈ F.domain K L u → b ∈ F.domain K L u → Data F K L A u z x y a b := by
  obtain ⟨R,hR,hx⟩ := hx
  obtain ⟨_,_,hy⟩ := hy
  obtain ⟨_,_,hz⟩ := hz
  obtain ⟨W,hw,hw',hgood⟩ := clean (hf.reg.and (ht.and (hz.and (hx.and hy))))
  let D (k m : ℕ) := {u | u ∈ W ∧ u ∈ A ∧ z ∈ F.domain K L u ∧ x ∈ F.domain K L u ∧
    y ∈ F.domain K L u ∧ a ∈ F.domain K L u ∧ b ∈ F.domain K L u ∧ R u = k ∧
    0 < f (u,z) ∧ f (u,z) ≤ (m:ℝ) * f (u,x) ∧ f (u,z) ≤ (m:ℝ) * f (u,y)}
  have hM (w : ℝ × F.Vᗮ) : Measurable (fun u => f (u,w)) :=
    hf.meas.comp (measurable_id.prodMk measurable_const)
  have hm (k m : ℕ) : MeasurableSet (D k m) := by
    simp only [D,Set.ofPred_and]
    refine hw.inter (h.meas.inter ((F.measurable_domain K L z).inter
      ((F.measurable_domain K L x).inter ((F.measurable_domain K L y).inter
      ((F.measurable_domain K L a).inter ((F.measurable_domain K L b).inter ?_))))))
    exact (measurableSet_eq_fun hR measurable_const).inter
      ((measurableSet_lt measurable_const (hM z)).inter
      ((measurableSet_le (hM z) (measurable_const.mul (hM x))).inter
        (measurableSet_le (hM z) (measurable_const.mul (hM y)))))
  have hd (k m : ℕ) : ∀ᵐ u ∂η, u ∈ D k m → Data F K L A u z x y a b := by
    have hA : D k m ⊆ A := fun _ hu => hu.2.1
    have hz' : ∀ u ∈ D k m, z ∈ F.domain K L u := fun _ hu => hu.2.2.1
    have hx' : ∀ u ∈ D k m, x ∈ F.domain K L u := fun _ hu => hu.2.2.2.1
    have hy' : ∀ u ∈ D k m, y ∈ F.domain K L u := fun _ hu => hu.2.2.2.2.1
    have hf' (u) (hu : u ∈ D k m) : ∀ t ∈ F.domain K L u, 0 < f (u,t) := by
      rcases (hgood u hu.1).1.2 with hp|hp
      · exact hp
      exact False.elim ((hu.2.2.2.2.2.2.2.2.1).ne' (hp _ (hz' _ hu)))
    have hRank (u) (hu : u ∈ D k m) :
        finrank ℝ (LinearMap.range (F.sample K L u x).toLinearMap) = k := by
      rw [← ((hgood _ hu.1).2.2.2.1 (hA hu) (hx' u hu) (hf' _ hu _ (hx' _ hu))).2]
      exact hu.2.2.2.2.2.2.2.1
    filter_upwards [h.dense_at hj hs hk hf (hm k m) hA hz' (fun _ hu => hf' _ hu _ (hz' _ hu))]
      with u hu hD
    refine ⟨D k m,hA,hD,hu hD,
      h.compare hj hs hk hf (hm k m) hA hz' hx' (Nat.cast_nonneg m)
        (fun _ hv => hv.2.2.2.2.2.2.2.2.2.1) u,
      h.compare hj hs hk hf (hm k m) hA hz' hy' (Nat.cast_nonneg m)
        (fun _ hv => hv.2.2.2.2.2.2.2.2.2.2) u,?_,?_,?_,?_,?_,?_,?_⟩
    · exact fun v hv => (hgood v hv.1).2.1 (hA hv) (hf' v hv)
    · exact fun v hv => ⟨hz' v hv,((hgood v hv.1).2.2.1 (hA hv)
        (hz' v hv) (hf' v hv _ (hz' v hv))).1⟩
    · exact fun v hv => ⟨hx' v hv,((hgood v hv.1).2.2.2.1 (hA hv)
        (hx' v hv) (hf' v hv _ (hx' v hv))).1⟩
    · exact fun v hv => ⟨hy' v hv,((hgood v hv.1).2.2.2.2 (hA hv)
        (hy' v hv) (hf' v hv _ (hy' v hv))).1⟩
    · exact fun _ hv => hv.2.2.2.2.2.1
    · exact fun _ hv => hv.2.2.2.2.2.2.1
    · exact fun v hv => (hRank v hv).trans (hRank u hD).symm
  filter_upwards [hw',ae_all_iff.mpr (fun k => ae_all_iff.mpr (hd k))]
    with u hu hd' hA hp hz' hx' hy' ha hb
  obtain ⟨m,hm'⟩ := exists_nat_gt (max (f (u,z)/f (u,x)) (f (u,z)/f (u,y)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hm'
  exact hd' (R u) m ⟨hu,hA,hz',hx',hy',ha,hb,rfl,hp _ hz',
    (div_le_iff₀ (hp _ hx')).mp h₁.le,(div_le_iff₀ (hp _ hy')).mp h₂.le⟩

end Site
end Dar.Boundary.Chart
