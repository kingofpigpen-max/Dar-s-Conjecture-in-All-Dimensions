module

public import Dar.FeasibleLimit
public import Dar.Rank

@[expose] public section

/-!
# Rank of the map in the selection constraint

Choose coordinates on the smaller contact span and project onto it.
The finite pairing bound is normalized to one by rescaling the map.
Conversely, minimality of the contact rank forces every admissible map
to this target dimension to be onto and determines its kernel.
-/

open MeasureTheory Set Module
open scoped Pointwise RealInnerProductSpace

namespace Dar.Selection

open Competitor

variable {n j r : ℕ} {w : ℝ} {μ : Measure (U n)}

/-- A finite measure admits a unit bound in its own contact dimension. -/
theorem feasible_in_dimension [IsFiniteMeasure μ] (hr : r = contactDimension μ) :
    ∃ T : E n →L[ℝ] E r, Feasible T μ 1 := by
  let V := Submodule.span ℝ (Subtype.val '' μ.support)
  have hd : finrank ℝ V = r := hr.symm
  let e : V ≃ₗᵢ[ℝ] E r := ((stdOrthonormalBasis ℝ V).reindex (finCongr hd)).repr
  let T := e.toContinuousLinearEquiv.toContinuousLinearMap.comp V.orthogonalProjectionOnto
  have hs : ∀ u ∈ μ.support, u.val ∈ (LinearMap.ker T.toLinearMap)ᗮ := by
    intro u hu
    have hu' : u.val ∈ V := Submodule.subset_span (mem_image_of_mem _ hu)
    apply (Submodule.mem_orthogonal _ _).mpr
    intro x hx
    have hx' : V.orthogonalProjectionOnto x = 0 :=
      e.injective ((show e (V.orthogonalProjectionOnto x) = 0 from hx).trans (map_zero e).symm)
    have hperp : x ∈ Vᗮ := V.orthogonalProjectionOnto_eq_zero_iff.mp hx'
    exact (V.mem_orthogonal' x).mp hperp _ hu'
  obtain ⟨c,hc⟩ := exists_feasible hs
  have hp : 0 < c + 1 := add_pos_of_nonneg_of_pos hc.nonneg zero_lt_one
  have h := (hc.mono (le_add_of_nonneg_right zero_le_one)).smul hp
  rw [div_self hp.ne'] at h
  exact ⟨_,h⟩

/-- Reversing the pair reverses the translating vector and preserves
both maximum position and the quotient. -/
theorem reverse_pair {P : Bodies n} {K L C : ConvexBody (E n)}
    (hp : (model.data w).Minimizer w n P) (pos : Position P K L C) :
    ∃ R : Bodies n, R.K = P.L ∧ R.L = P.K ∧
      (model.data w).Minimizer w n R ∧ Position R L K C := by
  have h₀ : volume.real (P.L ∩ P.K) = P.M := (congrArg volume.real
    (inter_comm P.L P.K)).trans hp.position
  have hmax : IsGreatest (range fun z => volume.real (P.L ∩ shift z P.K)) P.M := by
    refine ⟨⟨0,?_⟩,?_⟩
    · simpa [shift] using h₀
    rintro _ ⟨z,rfl⟩
    change volume.real (P.L ∩ (z +ᵥ P.K)) ≤ P.M
    rw [Measure.real,← measure_vadd volume (-z),vadd_set_inter,vadd_vadd,neg_add_cancel,
      zero_vadd,inter_comm]
    exact P.maximum.2 (mem_range_self (-z))
  have hsum : volume.real (P.L + P.K) = P.volumes.sumVol := by
    rw [add_comm]
    rfl
  let R : Bodies n := ⟨P.L,P.K,P.compactL,P.compactK,P.convexL,P.convexK,
    P.intL,P.intK,P.M,hmax,P.posM,P.posSum.trans_eq hsum.symm⟩
  refine ⟨R,rfl,rfl,⟨h₀,hp.normalized,?_⟩,?_⟩
  · refine hp.attained.trans ?_
    change P.volumes.quotient w n = R.volumes.quotient w n
    simp only [DarVolumes.quotient,Bodies.volumes,R,add_comm P.L P.K,mul_comm (volume.real P.L)]
  · obtain ⟨a,b,ha,hb⟩ := pos.translates
    refine ⟨⟨b,a,hb,ha⟩,pos.right,pos.left,?_,pos.inter.trans (inter_comm _ _),pos.inside,
      pos.unit,?_⟩
    · rw [add_comm]
      exact pos.sum.trans hsum.symm
    intro z
    rw [Measure.real,← measure_vadd volume (-z),vadd_set_inter,vadd_vadd,neg_add_cancel,
      zero_vadd,inter_comm]
    exact pos.maximum (-z)

variable {P Q : Bodies (j+1)} {K L C : ConvexBody (E (j+1))}
  {σ ν : Measure (U (j+1))} {T : E (j+1) →L[ℝ] E r}

/-- Start the selection with an ordered minimizing pair for which
the first contact measure has the least dimension. -/
theorem exists_admissible (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).HighMinimizer w contactRank j P)
    (hr : r = contactRank (j+1) P) :
    ∃ (R : Bodies (j+1)) (K L C : ConvexBody (E (j+1))) (T : E (j+1) →L[ℝ] E r),
      (model.data w).Minimizer w (j+1) R ∧ Position R K L C ∧ Admissible w T K L := by
  have hn := Nat.succ_pos j
  have hm := hp.2.2.1
  obtain ⟨K,L,C,pos⟩ := P.position hn hm.normalized
  obtain ⟨μ,ν,hc,hc'⟩ := pos.contacts hn
  have := hc.finite
  have := hc'.finite
  rw [pos.contactRank_eq_min hn model hw hw' hm hp.2.1 hc] at hr
  rcases le_total (contactDimension μ) (contactDimension ν) with h | h
  · obtain ⟨T,hT⟩ := feasible_in_dimension (μ := μ) (hr.trans (min_eq_left h))
    exact ⟨P,K,L,C,T,hm,pos,(pos.admissible_iff hn hw hw' hm hc T).1.mpr hT⟩
  · obtain ⟨T,hT⟩ := feasible_in_dimension (μ := ν) (hr.trans (min_eq_right h))
    obtain ⟨R,_,_,hR,hpos⟩ := reverse_pair hm pos
    exact ⟨R,L,K,C,T,hR,hpos,(pos.admissible_iff hn hw hw' hm hc T).2.mpr hT⟩

/-- Rank–nullity and minimality turn the support inclusion into equality.
In particular a limit of admissible maps cannot lose rank. -/
theorem admissible_rank (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).HighMinimizer w contactRank j P)
    (hr : r = contactRank (j+1) P)
    (hq : (model.data w).Minimizer w (j+1) Q) (pos : Position Q K L C)
    (hc : Contacts K L C σ ν) (had : Admissible w T K L) :
    Submodule.span ℝ (Subtype.val '' σ.support) = (LinearMap.ker T.toLinearMap)ᗮ ∧
      contactDimension σ = r ∧ finrank ℝ (LinearMap.ker T.toLinearMap)ᗮ = r ∧
      Function.Surjective T := by
  have := hc.finite
  have hn := Nat.succ_pos j
  have hf := (pos.admissible_iff hn hw hw' hq hc T).1.mp had
  have hsub : Submodule.span ℝ (Subtype.val '' σ.support) ≤ (LinearMap.ker T.toLinearMap)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    exact hf.support u hu
  have hlo : r ≤ contactDimension σ := by
    rw [hr]
    refine (hp.2.2.2.1 Q hq).trans ?_
    rw [pos.contactRank_eq_min hn model hw hw' hq hp.2.1 hc]
    exact min_le_left _ _
  have he : finrank ℝ (LinearMap.ker T.toLinearMap)ᗮ =
      finrank ℝ (LinearMap.range T.toLinearMap) := by
    have h₁ := T.toLinearMap.finrank_range_add_finrank_ker
    have h₂ := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker T.toLinearMap)
    omega
  have hup : finrank ℝ (LinearMap.range T.toLinearMap) ≤ r := by
    simpa only [finrank_euclideanSpace_fin] using (LinearMap.range T.toLinearMap).finrank_le
  have hle : contactDimension σ ≤ finrank ℝ (LinearMap.ker T.toLinearMap)ᗮ :=
    Submodule.finrank_mono hsub
  refine ⟨Submodule.eq_of_le_of_finrank_le hsub
    ((he.le.trans hup).trans hlo),le_antisymm (hle.trans (he.le.trans hup)) hlo,
    le_antisymm (he.le.trans hup) (hlo.trans hle),?_⟩
  change Function.Surjective T.toLinearMap
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top,finrank_euclideanSpace_fin]
  exact (hlo.trans hle).trans he.le

end Dar.Selection
