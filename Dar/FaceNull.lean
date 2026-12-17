module

public import Dar.FaceEndpoint
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Endpoint nullity for a fixed transverse section

Normalize the supporting displacement by dividing by one plus its
size. On the relevant faces this is contraction towards the point
selected by the section. Distinct contractions of the endpoints are
disjoint, and no contraction can send positive volume to zero.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Face
open Competitor

variable {n : ℕ} {Y B : ConvexBody (E n)} {s t : ℝ} {S : Set (E n)} {x y : E n} {u : U n}

private theorem contract_bundle (hx : (u,x) ∈ bundle Y) (hy : (u,y) ∈ bundle Y)
    (ht : 0 < t) : (u,(1+t)⁻¹ • (x+t • y)) ∈ bundle Y := by
  have hp : 0 < 1+t := by positivity
  have he : (1+t)⁻¹ + (1+t)⁻¹*t = 1 := by field_simp
  rw [smul_add,smul_smul]
  refine ⟨Y.convex hx.1 hy.1 (inv_nonneg.mpr hp.le) (by positivity) he,?_⟩
  change ⟪(1+t)⁻¹ • x + ((1+t)⁻¹*t) • y,u.val⟫ = h Y u
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
    show ⟪x,u.val⟫ = h Y u from hx.2,show ⟪y,u.val⟫ = h Y u from hy.2,← add_mul,he,one_mul]

private theorem contract_open {z : E n} (hs : 0 < s) (hst : s < t)
    (he : (1+s)⁻¹ • (x+s • y) = (1+t)⁻¹ • (z+t • y)) :
    x ∈ openSegment ℝ y z := by
  have hs' : 0 < 1+s := by positivity
  have ht' : 0 < 1+t := by linarith
  have h := congrArg (fun w : E n => ((1+s)*(1+t)) • w) he
  rw [smul_smul,smul_smul,show (1+s)*(1+t)*(1+s)⁻¹ = (1+t) by field_simp,
    show (1+s)*(1+t)*(1+t)⁻¹ = (1+s) by field_simp] at h
  refine ⟨(t-s)/(1+t),(1+s)/(1+t),div_pos (sub_pos.mpr hst) ht',div_pos hs' ht',
    by field_simp; ring,?_⟩
  apply smul_right_injective (E n) ht'.ne'
  dsimp only
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ ht'.ne',mul_div_cancel₀ _ ht'.ne']
  calc
    _ = (1+s) • (z+t • y) - ((1+t)*s) • y := by module
    _ = _ := by rw [← h]; module

variable [NeZero n]

def exceptional (Y B : ConvexBody (E n)) : Set (E n) :=
  {x | 0 < coreDist Y x ∧ (gaussDirection Y x,nearest Y x) ∈ endpoint Y B}

theorem measurable_exceptional (Y B : ConvexBody (E n)) : MeasurableSet (exceptional Y B) :=
  (isOpen_lt continuous_const (coreDist_continuous Y)).measurableSet.inter
    ((measurable_endpoint Y B).preimage
      ((measurable_gaussDirection Y).prodMk (nearest_lipschitz Y).continuous.measurable))

private theorem contract_ray (hB : B ≤ Y) (ht : 0 < t) (hx : x ∈ exceptional Y B)
    (hy : (gaussDirection Y x,y) ∈ bundle B) :
    let z := (1+t)⁻¹ • (x+t • y)
    gaussDirection Y z = gaussDirection Y x ∧
      nearest Y z = (1+t)⁻¹ • (nearest Y x+t • y) := by
  have h := contract_bundle (direction_bundle hx.1) (endpoint_shared hB hx.2 hy) ht
  have hr : 0 < (1+t)⁻¹ * coreDist Y x := mul_pos (by positivity) hx.1
  have he : (1+t)⁻¹ • (x+t • y) = (1+t)⁻¹ • (nearest Y x+t • y) +
      ((1+t)⁻¹ * coreDist Y x) • (gaussDirection Y x).val := by
    rw [← smul_smul,← smul_add,add_right_comm _ (t • y),direction_decomp hx.1]
  dsimp only
  rw [he]
  exact ⟨direction_ray h hr,nearest_ray h hr.le⟩

private theorem contract_disjoint (hB : B ≤ Y) (hS : S ⊆ exceptional Y B)
    (hs : 0 < s) (hst : s < t) :
    Disjoint ((1+s)⁻¹ • slide Y B s S) ((1+t)⁻¹ • slide Y B t S) := by
  apply disjoint_left.mpr
  rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩ ⟨_,⟨z,hz,w,hw,rfl⟩,he⟩
  obtain ⟨hu,hn⟩ := contract_ray hB hs (hS hx) hy
  obtain ⟨hu',hn'⟩ := contract_ray hB (hs.trans hst) (hS hz) hw
  dsimp only at he
  rw [he] at hu' hn'
  have heu := hu'.symm.trans hu
  rw [heu] at hw
  have hyw := endpoint_unique (hS hx).2 hy hw
  subst w
  have hb := direction_bundle (hS hz).1
  rw [heu] at hb
  exact (hS hx).2.2.2 ⟨y,nearest Y z,hy,hb,contract_open hs hst (hn.symm.trans hn')⟩

theorem exceptional_null (hB : B ≤ Y) : volume (exceptional Y B) = 0 := by
  by_contra! h
  obtain ⟨S,hs,hc,hv⟩ := (measurable_exceptional Y B).exists_lt_isCompact (pos_of_ne_zero h)
  have hp : ∀ x ∈ S, 0 < coreDist Y x := fun x hx => (hs hx).1
  let A := fun t : ℝ => (1+Real.exp t)⁻¹ • slide Y B (Real.exp t) S
  have hm : ∀ t, MeasurableSet (A t) := fun t =>
    ((compact_slide hc hp B _).smul _).measurableSet
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro a b hab
    rcases hab.lt_or_gt with h|h
    · exact contract_disjoint hB hs (Real.exp_pos _) (Real.exp_lt_exp.mpr h)
    · exact (contract_disjoint hB hs (Real.exp_pos _) (Real.exp_lt_exp.mpr h)).symm
  apply Set.not_countable_univ (α := ℝ)
  apply (Measure.countable_meas_pos_of_disjoint_iUnion (μ := volume) hm hd).mono
  intro t _
  change 0 < volume ((1+Real.exp t)⁻¹ • slide Y B (Real.exp t) S)
  rw [Measure.addHaar_smul_of_nonneg _ (by positivity)]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (hv.trans_le (volume_slide hc hp B (Real.exp_pos t).le)).ne'

end Dar.Boundary.Face
