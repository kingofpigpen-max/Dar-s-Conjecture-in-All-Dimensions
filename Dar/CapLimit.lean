module

public import Dar.Quantile

@[expose] public section

/-!
# Limits of caps with full projection

As the relative volume vanishes, the cutting height tends to the support
value, even for a moving normal. If every cap meets every fiber of a
linear map, the limiting face does too. This forces additivity of the
support function in all directions orthogonal to the kernel.
-/

open MeasureTheory Set Filter
open scoped Pointwise Topology RealInnerProductSpace

namespace Dar

open Competitor

variable {n r : ℕ} {X : ConvexBody (E n)} {u : U n}
  {v : ℕ → U n} {p : ℕ → Ioo (0 : ℝ) 1}

/-- A cap below the support level contains a nonempty open subset. -/
theorem cap_volume_pos (hX : (interior (X : Set (E n))).Nonempty) {s : ℝ}
    (hs : s < h X u) : 0 < volume.real (capSet X u s) := by
  obtain ⟨x,hx,he⟩ := X.exists_mem_inner_eq_innerSupportFun u.val
  have hcl : x ∈ closure (interior (X : Set (E n))) := by
    rw [X.convex.closure_interior_eq_closure_of_nonempty_interior hX, X.isClosed.closure_eq]
    exact hx
  have ho : IsOpen {y : E n | s < ⟪y,u.val⟫} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hne := mem_closure_iff.mp hcl _ ho (show s < ⟪x,u.val⟫ from hs.trans_eq he.symm)
  have hp := (ho.inter isOpen_interior).measure_pos volume hne
  have hsub : {y : E n | s < ⟪y,u.val⟫} ∩ interior (X : Set (E n)) ⊆ capSet X u s :=
    fun _ hy => ⟨interior_subset hy.2,le_of_lt hy.1⟩
  exact ENNReal.toReal_pos (hp.trans_le (measure_mono hsub)).ne'
    (isCompact_capSet X u s).measure_lt_top.ne

/-- Convergence of the cutting height as the fractions tend to zero. -/
theorem tendsto_capHeight_zero (hX : (interior (X : Set (E n))).Nonempty)
    (hu : Tendsto v atTop (𝓝 u)) (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0)) :
    Tendsto (fun i => capHeight hX (v i) (p i)) atTop (𝓝 (h X u)) := by
  refine tendsto_order.mpr ⟨fun s hs => ?_,fun s hs => ?_⟩
  · have hm : Tendsto (fun i => (p i).val * volume.real (X : Set (E n))) atTop (𝓝 0) := by
      simpa only [zero_mul] using hp.mul_const (volume.real (X : Set (E n)))
    have hv : Tendsto (fun i => volume.real (capSet X (v i) s)) atTop
        (𝓝 (volume.real (capSet X u s))) :=
      ((continuous_capVolume X).tendsto (u,s)).comp (hu.prodMk_nhds tendsto_const_nhds)
    filter_upwards [hm.eventually_lt hv (cap_volume_pos hX hs)] with i hi
    exact (lt_capHeight_iff hX (v i) (p i)).mpr hi
  · have hv : Tendsto (fun i => h X (v i)) atTop (𝓝 (h X u)) :=
      ((Convex.continuous_innerSupportFun_sphere X).tendsto u).comp hu
    filter_upwards [(tendsto_order.mp hv).2 s hs] with i hi
    exact (capHeight_bounds hX (v i) (p i)).2.trans hi

/-- For each fixed fiber take a convergent subsequence of its cap
points. No single choice of subsequence for all fibers is required. -/
theorem cap_saturation (hX : (interior (X : Set (E n))).Nonempty)
    (T : E n →L[ℝ] E r) (hu : Tendsto v atTop (𝓝 u))
    (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0))
    (hproj : ∀ i, T '' (capBody hX (v i) (p i) : Set (E n)) = T '' (X : Set (E n))) :
    ∀ x ∈ X, ∃ y ∈ X, T y = T x ∧ ⟪y,u.val⟫ = h X u := by
  intro x hx
  have hex (i : ℕ) : ∃ y ∈ X, T y = T x ∧ capHeight hX (v i) (p i) ≤ ⟪y,(v i).val⟫ := by
    have hm : T x ∈ T '' (capBody hX (v i) (p i) : Set (E n)) :=
      (hproj i).symm.subset (mem_image_of_mem T hx)
    obtain ⟨y,hy,he⟩ := hm
    exact ⟨y,hy.1,he,hy.2⟩
  choose y hy he ht using hex
  obtain ⟨z,hz,φ,hφ,hy'⟩ := X.isCompact.tendsto_subseq hy
  refine ⟨z,hz,?_,le_antisymm (X.inner_le_innerSupportFun _ hz) ?_⟩
  · have hl : Tendsto (fun i => T (y (φ i))) atTop (𝓝 (T z)) :=
      (T.continuous.tendsto z).comp hy'
    exact tendsto_nhds_unique hl (by simp_rw [he]; exact tendsto_const_nhds)
  · have hlim := (tendsto_capHeight_zero hX hu hp).comp hφ.tendsto_atTop
    have hv := (continuous_subtype_val.tendsto u).comp (hu.comp hφ.tendsto_atTop)
    exact le_of_tendsto_of_tendsto hlim (hy'.inner hv) (Eventually.of_forall fun i => ht (φ i))

private theorem inner_eq_of_image_eq {T : E n →L[ℝ] E r} {x y d : E n}
    (he : T y = T x) (hd : d ∈ (LinearMap.ker T.toLinearMap)ᗮ) : ⟪y,d⟫ = ⟪x,d⟫ := by
  have hk : y-x ∈ LinearMap.ker T.toLinearMap := by
    change T (y-x) = 0
    rw [map_sub,he,sub_self]
  have h := (Submodule.mem_orthogonal _ _).mp hd _ hk
  rwa [inner_sub_left,sub_eq_zero] at h

/-- A face meeting every fiber has normal outside the orthogonal
complement of the kernel, since the body has nonempty interior. -/
theorem saturation_not_orthogonal (hX : (interior (X : Set (E n))).Nonempty)
    (T : E n →L[ℝ] E r)
    (hs : ∀ x ∈ X, ∃ y ∈ X, T y = T x ∧ ⟪y,u.val⟫ = h X u) :
    u.val ∉ (LinearMap.ker T.toLinearMap)ᗮ := by
  intro hu
  have hsub : (X : Set (E n)) ⊆ {x | ⟪x,u.val⟫ = h X u} := by
    intro x hx
    obtain ⟨y,_,he,hy⟩ := hs x hx
    exact (inner_eq_of_image_eq he hu).symm.trans hy
  exact (Measure.measure_pos_of_nonempty_interior volume hX).ne'
    (measure_mono_null hsub (null_cap_plane _ _))

/-- Maximizing a functional constant on each fiber and then passing
to the exposed face yields a common maximizer of both functionals. -/
theorem saturation_support_add (T : E n →L[ℝ] E r)
    (hs : ∀ x ∈ X, ∃ y ∈ X, T y = T x ∧ ⟪y,u.val⟫ = h X u)
    {d : E n} (hd : d ∈ (LinearMap.ker T.toLinearMap)ᗮ) :
    X.innerSupportFun (d+u.val) = X.innerSupportFun d + h X u := by
  apply le_antisymm
  · apply ConvexBody.innerSupportFun_le_iff.mpr
    intro x hx
    rw [inner_add_right]
    exact add_le_add (X.inner_le_innerSupportFun _ hx) (X.inner_le_innerSupportFun _ hx)
  obtain ⟨x,hx,hex⟩ := X.exists_mem_inner_eq_innerSupportFun d
  obtain ⟨y,hy,he,heu⟩ := hs x hx
  have hle := X.inner_le_innerSupportFun (d+u.val) hy
  rwa [inner_add_right,heu,inner_eq_of_image_eq he hd,hex] at hle

theorem cap_not_orthogonal (hX : (interior (X : Set (E n))).Nonempty)
    (T : E n →L[ℝ] E r) (hu : Tendsto v atTop (𝓝 u))
    (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0))
    (hproj : ∀ i, T '' (capBody hX (v i) (p i) : Set (E n)) = T '' (X : Set (E n))) :
    u.val ∉ (LinearMap.ker T.toLinearMap)ᗮ :=
  saturation_not_orthogonal hX T (cap_saturation hX T hu hp hproj)

theorem cap_support_add (hX : (interior (X : Set (E n))).Nonempty)
    (T : E n →L[ℝ] E r) (hu : Tendsto v atTop (𝓝 u))
    (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0))
    (hproj : ∀ i, T '' (capBody hX (v i) (p i) : Set (E n)) = T '' (X : Set (E n)))
    {d : E n} (hd : d ∈ (LinearMap.ker T.toLinearMap)ᗮ) :
    X.innerSupportFun (d+u.val) = X.innerSupportFun d + h X u :=
  saturation_support_add T (cap_saturation hX T hu hp hproj) hd

end Dar
