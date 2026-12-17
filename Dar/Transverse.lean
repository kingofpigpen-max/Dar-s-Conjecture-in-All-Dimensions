module

public import Dar.PrekopaExterior

@[expose] public section

/-!
# The common transverse space

Joint convexity of a field of quadratic forms forces a common
kernel in the interior. Compression to its orthogonal complement
gives a positive definite field with a genuine inverse.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Dar.Transverse
open Prekopa

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

structure Joint (O : Set X) (A : X → Operator F) : Prop where
  convex : Convex ℝ O
  isOpen : IsOpen O
  positive : ∀ z ∈ O, (A z).IsPositive
  bound : ∀ x ∈ O, ∀ y ∈ O, ∀ a b : F, ∀ t ∈ Icc (0:ℝ) 1,
    ⟪A ((1-t) • x+t • y) ((1-t) • a+t • b),(1-t) • a+t • b⟫ ≤
      (1-t)*⟪A x a,a⟫+t*⟪A y b,b⟫

variable [FiniteDimensional ℝ F] {O : Set X} {A : X → Operator F} {x z : X}

noncomputable def restrict (W : Submodule ℝ F) (A : X → Operator F) (z : X) : Operator W :=
  W.orthogonalProjectionOnto.comp ((A z).comp W.subtypeL)

noncomputable def radius (W : Submodule ℝ F) (A : X → Operator F) (z : X) : Operator W :=
  (restrict W A z).inverse

theorem zero_of_inner {B : Operator F} (hb : B.IsPositive) {v : F} (hv : ⟪B v,v⟫ ≤ 0) :
    B v = 0 := by
  obtain ⟨S,hs⟩ := factor hb
  have h := hv.antisymm (hb.inner_nonneg_left v)
  rw [hs,inner_self_eq_zero] at h
  rw [← inner_self_eq_zero (𝕜 := ℝ),hs,h,inner_zero_left]

namespace Joint

theorem ker_le (h : Joint O A) (hx : x ∈ O) (hz : z ∈ O) :
    LinearMap.ker (A x).toLinearMap ≤ LinearMap.ker (A z).toLinearMap := by
  let y (t : ℝ) := (1-t)⁻¹ • (z-t • x)
  have hc : ContinuousAt y 0 := by
    unfold y
    exact ((continuousAt_const.sub continuousAt_id).inv₀ (by simp)).smul
      (continuousAt_const.sub (continuousAt_id.smul continuousAt_const))
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 ∧ y t ∈ O := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 from one_pos)),
      eventually_nhdsWithin_of_eventually_nhds
        (hc.preimage_mem_nhds (h.isOpen.mem_nhds (by simpa [y] using hz)))] with t h₀ h₁ h₂
    exact ⟨h₀,h₁,h₂⟩
  obtain ⟨t,ht,ht',hy⟩ := he.exists
  have hy' : (1-t) • y t + t • x = z := by
    unfold y
    rw [smul_inv_smul₀ (sub_ne_zero.mpr ht'.ne'),sub_add_cancel]
  intro v hv
  have h₁ := h.bound _ hy _ hx 0 v t ⟨ht.le,ht'.le⟩
  change A x v = 0 at hv
  simp only [hy',smul_zero,zero_add,map_smul,real_inner_smul_left,real_inner_smul_right,
    map_zero,inner_zero_left,hv,mul_zero] at h₁
  exact zero_of_inner (h.positive _ hz) (nonpos_of_mul_nonpos_right
    (nonpos_of_mul_nonpos_right h₁ ht) ht)

theorem ker_eq (h : Joint O A) (hx : x ∈ O) (hz : z ∈ O) :
    LinearMap.ker (A x).toLinearMap = LinearMap.ker (A z).toLinearMap :=
  le_antisymm (h.ker_le hx hz) (h.ker_le hz hx)

theorem range_eq (h : Joint O A) (hx : x ∈ O) (hz : z ∈ O) :
    LinearMap.range (A x).toLinearMap = LinearMap.range (A z).toLinearMap := by
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range (A x).toLinearMap),
    (h.positive _ hx).isSymmetric.orthogonal_range,h.ker_eq hx hz,
    ← (h.positive _ hz).isSymmetric.orthogonal_range,Submodule.orthogonal_orthogonal]

theorem restrict_positive (h : Joint O A) (W : Submodule ℝ F) (hz : z ∈ O) :
    (restrict W A z).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).mpr ⟨?_,?_⟩
  · intro a b
    change ⟪W.orthogonalProjectionOnto (A z a.val),b⟫ =
      ⟪a,W.orthogonalProjectionOnto (A z b.val)⟫
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact (h.positive _ hz).isSymmetric _ _
  · intro a
    change 0 ≤ ⟪W.orthogonalProjectionOnto (A z a.val),a⟫
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact (h.positive _ hz).inner_nonneg_left _

theorem restrict_definite (h : Joint O A) (hx : x ∈ O) (hz : z ∈ O) :
    Definite (restrict (LinearMap.range (A x).toLinearMap) A z) := by
  let W := LinearMap.range (A x).toLinearMap
  intro v hv
  change 0 < ⟪W.orthogonalProjectionOnto (A z v.val),v⟫
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  by_contra! hh
  have hn : v.val ∈ LinearMap.ker (A z).toLinearMap := zero_of_inner (h.positive _ hz) hh
  rw [← h.ker_eq hx hz,← (h.positive _ hx).isSymmetric.orthogonal_range] at hn
  apply hv
  exact Subtype.ext ((inner_self_eq_zero (𝕜 := ℝ)).mp (hn v.val v.property))

theorem restrict_apply (h : Joint O A) (hx : x ∈ O) (hz : z ∈ O) (v : F) :
    let W := LinearMap.range (A x).toLinearMap
    restrict W A z (W.orthogonalProjectionOnto v) = W.orthogonalProjectionOnto (A z v) := by
  let W := LinearMap.range (A x).toLinearMap
  have hn : v - (W.orthogonalProjectionOnto v).val ∈ Wᗮ := by
    intro a ha
    rw [inner_sub_right,sub_eq_zero]
    let u : W := ⟨a,ha⟩
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left u v).symm
  rw [(h.positive _ hx).isSymmetric.orthogonal_range,h.ker_eq hx hz] at hn
  change A z (v - (W.orthogonalProjectionOnto v).val) = 0 at hn
  rw [map_sub,sub_eq_zero] at hn
  exact congrArg W.orthogonalProjectionOnto hn.symm

theorem radius_restrict (h : Joint O A) (hx : x ∈ O) (hz : z ∈ O) :
    let W := LinearMap.range (A x).toLinearMap
    radius W A z * restrict W A z = 1 := by
  dsimp only [radius]
  rw [← ContinuousLinearMap.ringInverse_eq_inverse]
  exact Ring.inverse_mul_cancel _ (h.restrict_definite hx hz).isUnit

theorem restrict_radius (h : Joint O A) (hx : x ∈ O) (hz : z ∈ O) :
    let W := LinearMap.range (A x).toLinearMap
    restrict W A z * radius W A z = 1 := by
  dsimp only [radius]
  rw [← ContinuousLinearMap.ringInverse_eq_inverse]
  exact Ring.mul_inverse_cancel _ (h.restrict_definite hx hz).isUnit

theorem radius_apply (h : Joint O A) (hx : x ∈ O) (hz : z ∈ O) (v : F) :
    let W := LinearMap.range (A x).toLinearMap
    radius W A z (W.orthogonalProjectionOnto (A z v)) = W.orthogonalProjectionOnto v := by
  dsimp only
  rw [← h.restrict_apply hx hz,← mul_apply_eq_comp,h.radius_restrict hx hz,
    one_apply_eq_self]

end Joint

end Dar.Transverse
