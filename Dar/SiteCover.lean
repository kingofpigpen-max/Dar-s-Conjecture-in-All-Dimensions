module

public import Dar.SiteRegion

@[expose] public section

open Set MeasureTheory ConvexBody Filter Topology TopologicalSpace Module
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary.Chart
open Competitor

variable {n j d : ℕ} {K L Y : ConvexBody (E n)} {u : U n}

/-!
# A countable covering of the nonfacet normals

First choose a kernel and then a vertical direction in the kernel.
The choices of the section level and the positive lower bound for
the vertical component are made in the fixed frame.
-/

variable {P : U n → Prop} {η : Measure (U n)} {s : ℝ}

theorem SiteLaw.kernel [NeZero j] (h : SiteLaw η K L P) (hj : 2 ≤ j)
    (hs : 0 < s) (he : K+L = Y+s • unitBall n)
    (T : E n →L[ℝ] E d) (hd : finrank ℝ T.ker = j) :
    ∀ᵐ u ∂η, Function.Bijective (T.comp (affineSpan ℝ (exposed (K+L) u)).direction.subtypeL) →
      P u := by
  let e : T.ker ≃ₗᵢ[ℝ] E j := ((stdOrthonormalBasis ℝ T.ker).reindex (finCongr hd)).repr
  let : Nonempty (U j) := (NormedSpace.sphere_nonempty.mpr zero_le_one :
    (Metric.sphere (0 : E j) 1).Nonempty).to_subtype
  let F (i : ℕ) : Frame n j := ⟨T.ker,e,denseSeq (U j) i⟩
  have hm := ae_all_iff.mpr (fun i => h.frame hj hs he (F i))
  filter_upwards [hm] with u hu ht
  have hi := transverse_index ht
  let y := e (T.ker.orthogonalProjectionOnto u.val)
  have hy : y ≠ 0 := (map_ne_zero_iff e e.injective).mpr (transverse_normal hi)
  let z : U j := ⟨NormedSpace.normalize y,mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize_eq_one_iff.mpr hy)⟩
  have hp : 0 < ⟪y,z.val⟫ := by
    change 0 < ⟪y,NormedSpace.normalize y⟫
    rw [NormedSpace.normalize,real_inner_smul_right,real_inner_self_eq_norm_sq]
    positivity
  obtain ⟨i,hv⟩ := (denseRange_denseSeq (U j)).exists_mem_open
    (isOpen_lt (continuous_const (y := (0:ℝ))) (by fun_prop :
      Continuous fun v : U j => ⟪y,v.val⟫)) ⟨z,hp⟩
  apply hu i _ hi
  change 0 < ⟪u.val,(F i).lift (F i).vertical.val⟫
  rw [← Frame.part_inner]
  exact hv

theorem SiteLaw.transverse (h : SiteLaw η K L P) (hs : 0 < s) (he : K+L = Y+s • unitBall n)
    (T : E n →L[ℝ] E d) :
    ∀ᵐ u ∂η, d ≠ n-1 →
      Function.Bijective (T.comp (affineSpan ℝ (exposed (K+L) u)).direction.subtypeL) →
      finrank ℝ (affineSpan ℝ (exposed (K+L) u)).direction = d → P u := by
  by_cases hj : 2 ≤ finrank ℝ T.ker
  · let : NeZero (finrank ℝ T.ker) := ⟨by omega⟩
    filter_upwards [h.kernel hj hs he T rfl] with u hu _ hi _
    exact hu hi
  filter_upwards with u hne hi hd
  have ht := transverse_dim hi
  have hl : (affineSpan ℝ (exposed (K+L) u)).direction < ⊤ :=
    lt_top_iff_ne_top.mpr fun he => normal_not_direction (K+L) u (by rw [he]; trivial)
  have hl' := Submodule.finrank_lt_finrank_of_lt hl
  rw [finrank_top,finrank_euclideanSpace_fin] at hl'
  omega

theorem ae_of_site (hs : 0 < s) (he : K+L = Y+s • unitBall n) (h : SiteLaw η K L P) :
    ∀ᵐ u ∂η, finrank ℝ (affineSpan ℝ (exposed (K+L) u)).direction ≠ n-1 → P u := by
  have hm := ae_all_iff.mpr fun d : ℕ => ae_all_iff.mpr fun i : ℕ =>
    h.transverse hs he (denseSeq (E n →L[ℝ] E d) i)
  filter_upwards [hm] with u hu hne
  let W := (affineSpan ℝ (exposed (K+L) u)).direction
  obtain ⟨i,hi⟩ := Face.exists_transverse W (finrank ℝ W) rfl
  exact hu _ i hne hi rfl

end Dar.Boundary.Chart
