module

public import Dar.SectionDomain

@[expose] public section

/-!
# A countable system of parameter simplices

For every open set and every one of its points, one of the simplices
has that point in its interior and all its vertices in the set. We
use strictly positive barycentric coordinates on each such interior.
-/

open Set Filter Topology TopologicalSpace
namespace Dar.Boundary.Chart
variable (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

abbrev Vertex := Option (Fin (Module.finrank ℝ Y))

namespace Cell
noncomputable def vertex : Vertex Y → Y
  | none => -(∑ i, Module.finBasis ℝ Y i)
  | some i => -(∑ i, Module.finBasis ℝ Y i) +
      ((Module.finrank ℝ Y : ℝ)+1) • Module.finBasis ℝ Y i

noncomputable def coord (i : Fin (Module.finrank ℝ Y)) (y : Y) : ℝ :=
  (1+(Module.finBasis ℝ Y).equivFun y i) / ((Module.finrank ℝ Y : ℝ)+1)

noncomputable def bary : Vertex Y → Y → ℝ
  | none => fun y => 1 - ∑ i, coord Y i y
  | some i => coord Y i

variable {Y}
private theorem bary_sum (y : Y) : ∑ i, bary Y i y = 1 := by
  rw [Fintype.sum_option]
  simp [bary]

private theorem bary_vec (y : Y) : ∑ i, bary Y i y • vertex Y i = y := by
  let b := Module.finBasis ℝ Y
  let N : ℝ := (Module.finrank ℝ Y : ℝ)+1
  have hn : 0 < N := Nat.cast_add_one_pos _
  have h (i : Fin (Module.finrank ℝ Y)) :
      bary Y (some i) y • vertex Y (some i) =
        bary Y (some i) y • vertex Y none + (b i + b.equivFun y i • b i) := by
    change ((1+b.equivFun y i)/N) • (vertex Y none + N • b i) = _
    rw [smul_add,smul_smul,div_mul_cancel₀ _ hn.ne',add_smul,one_smul]
    rfl
  rw [Fintype.sum_option]
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_smul,← add_assoc,←add_smul,
    ← Fintype.sum_option (fun i => bary Y i y),bary_sum,one_smul,b.sum_equivFun]
  exact neg_add_cancel_left _ _

variable (Y)
private theorem bary_pos (i : Vertex Y) : 0 < bary Y i 0 := by
  cases i with
  | some i =>
    simp only [bary,coord,map_zero,Pi.zero_apply,add_zero]
    positivity
  | none =>
    simp only [bary,coord,map_zero,Pi.zero_apply,add_zero,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    have h : (0:ℝ) < (Module.finrank ℝ Y : ℝ)+1 := Nat.cast_add_one_pos _
    field_simp
    linarith

private theorem coord_smooth (i : Fin (Module.finrank ℝ Y)) : ContDiff ℝ 2 (coord Y i) := by
  have h : ContDiff ℝ 2 (fun y => (Module.finBasis ℝ Y).equivFun y i) :=
    ((LinearMap.proj i).comp (Module.finBasis ℝ Y).equivFun.toLinearMap).toContinuousLinearMap.contDiff
  exact (contDiff_const.add h).div_const _

private theorem bary_smooth (i : Vertex Y) : ContDiff ℝ 2 (bary Y i) := by
  cases i with
  | some i => exact coord_smooth Y i
  | none => exact contDiff_const.sub (ContDiff.sum fun i _ => coord_smooth Y i)

noncomputable def q (m : ℕ) : Y := denseSeq Y (Nat.unpair m).1
noncomputable def r (m : ℕ) : ℝ := 1 / ((Nat.unpair m).2 + 1 : ℝ)

noncomputable def point (m : ℕ) (i : Vertex Y) := q Y m + r m • vertex Y i

noncomputable def weight (m : ℕ) (i : Vertex Y) (y : Y) :=
  bary Y i ((r m)⁻¹ • (y - q Y m))

noncomputable def region (m : ℕ) := {y | ∀ i, 0 < weight Y m i y}

theorem smooth (m : ℕ) (i : Vertex Y) : ContDiff ℝ 2 (weight Y m i) :=
  (bary_smooth Y i).comp (contDiff_const.smul (contDiff_id.sub contDiff_const))

theorem isOpen (m : ℕ) : IsOpen (region Y m) := by
  simp only [region,ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (smooth Y m i).continuous

variable {Y}
theorem sum (m : ℕ) (y : Y) : ∑ i, weight Y m i y = 1 := bary_sum _

theorem combine (m : ℕ) (y : Y) : ∑ i, weight Y m i y • point Y m i = y := by
  have hr : 0 < r m := by unfold r; positivity
  simp only [point,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,sum,one_smul]
  simp_rw [smul_comm (weight Y m _ y) (r m),← Finset.smul_sum]
  unfold weight
  rw [bary_vec,smul_inv_smul₀ hr.ne',add_sub_cancel]

theorem cover {S : Set Y} (hs : IsOpen S) {y : Y} (hy : y ∈ S) :
    ∃ m, y ∈ region Y m ∧ ∀ i, point Y m i ∈ S := by
  have h₁ : ∀ᶠ k : ℕ in atTop, ∀ i : Vertex Y, y+(1/((k:ℝ)+1)) • vertex Y i ∈ S := by
    apply eventually_all.mpr
    intro i
    have hh : Tendsto (fun k : ℕ => y+(1/((k:ℝ)+1)) • vertex Y i) atTop (𝓝 y) := by
      have h : Tendsto (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := y)).add (h.smul
        (tendsto_const_nhds (x := vertex Y i)))
    exact hh.eventually (hs.mem_nhds hy)
  obtain ⟨k,hk⟩ := h₁.exists
  let a : ℝ := 1 / ((k:ℝ)+1)
  let B := {z : Y | ∀ i, 0 < bary Y i (a⁻¹ • (y-z)) ∧ z+a • vertex Y i ∈ S}
  have hb : IsOpen B := by
    simp only [B,ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    have h : Continuous (fun z : Y => bary Y i (a⁻¹ • (y-z))) :=
      (bary_smooth Y i).continuous.comp (show Continuous (fun z : Y => a⁻¹ • (y-z)) by fun_prop)
    exact (isOpen_lt (continuous_const (y := (0:ℝ))) h).inter
      (hs.preimage (show Continuous (fun z : Y => z+a • vertex Y i) by fun_prop))
  obtain ⟨l,hl⟩ := (denseRange_denseSeq Y).exists_mem_open hb
    ⟨y,fun i => ⟨by simpa using bary_pos Y i,hk i⟩⟩
  refine ⟨Nat.pair l k,fun i => ?_,fun i => ?_⟩
  · simpa only [weight,q,r,Nat.unpair_pair] using (hl i).1
  · simpa only [point,q,r,Nat.unpair_pair] using (hl i).2

end Cell
end Dar.Boundary.Chart
