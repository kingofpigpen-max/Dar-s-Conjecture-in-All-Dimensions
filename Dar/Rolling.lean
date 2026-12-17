module

public import Dar.SelectionMatrix
public import Mathlib.Analysis.Convex.Strong
public import PaperLib.Analysis.Convex.ConjugateMongeAmpere

@[expose] public section

/-!
# A ball summand from the squared support function

Strong convexity of the squared support function gives a uniform
quadratic separation from each supporting linear function on the
sphere. The centers of the corresponding inscribed balls determine
the required summand.
-/

open Set ConvexBody Convex Metric
open scoped RealInnerProductSpace Pointwise

namespace Dar.Rolling
open Competitor

variable {n : ℕ} {K : ConvexBody (E n)}

/-- The two-homogeneous potential of a convex body. -/
noncomputable def F (K : ConvexBody (E n)) (x : E n) := K.innerSupportFun x ^ 2 / 2

theorem support_pos (hK : (0 : E n) ∈ interior (K : Set (E n))) (u : U n) :
    0 < K.innerSupportFun u.val := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  have h := mem_sphere_zero_iff_norm.mp u.property
  have hm : (r/2) • u.val ∈ K := by
    apply hr'
    rw [mem_ball,dist_zero_right,norm_smul,h,mul_one,Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  apply lt_of_lt_of_le _ (K.inner_le_innerSupportFun u.val hm)
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,h,one_pow,mul_one]
  exact half_pos hr

/-- The supporting point in direction u gives a tangent ball with
radius bounded below independently of u. -/
private theorem tangent_bound {c : ℝ} (hc : 0 < c)
    (hK : (0 : E n) ∈ interior (K : Set (E n))) (hf : StrongConvexOn univ c (F K))
    (u v : U n) {x : E n} (hx : x ∈ K) (hu : ⟪x,u.val⟫ = K.innerSupportFun u.val) :
    c * (1 - ⟪u.val,v.val⟫) ≤
      2 * K.innerSupportFun u.val * (K.innerSupportFun v.val - ⟪x,v.val⟫) := by
  let A := K.innerSupportFun u.val
  let B := K.innerSupportFun v.val
  let t := A / B
  have ha : 0 < A := support_pos hK u
  have hb : 0 < B := support_pos hK v
  have ht : 0 < t := div_pos ha hb
  have htb : t * B = A := div_mul_cancel₀ _ hb.ne'
  let m := (1/2:ℝ) • u.val + (1/2:ℝ) • (t • v.val)
  have hi : K.innerSupportFun (t • v.val) = A :=
    (innerSupportFun_smul_of_nonneg K _ ht.le).trans htb
  have hmid : K.innerSupportFun m ^ 2 / 2 ≤ A ^ 2 / 2 -
      c / 8 * ‖u.val - t • v.val‖ ^ 2 := by
    have h := hf.2 (mem_univ u.val) (mem_univ (t • v.val)) (show 0 ≤ (1/2:ℝ) by norm_num)
      (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
    simp only [F,hi,smul_eq_mul] at h
    exact h.trans_eq (by unfold A; ring)
  have hlow : A / 2 + t / 2 * ⟪x,v.val⟫ ≤ K.innerSupportFun m := by
    apply le_trans _ (K.inner_le_innerSupportFun m hx)
    unfold m
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,hu]
    unfold A
    exact le_of_eq (by ring)
  have hnorm : 2 * t * (1 - ⟪u.val,v.val⟫) ≤ ‖u.val - t • v.val‖ ^ 2 := by
    rw [norm_sub_sq_real,norm_smul,real_inner_smul_right,Real.norm_of_nonneg ht.le,
      mem_sphere_zero_iff_norm.mp u.property,mem_sphere_zero_iff_norm.mp v.property]
    nlinarith [sq_nonneg (1-t)]
  change c * _ ≤ 2 * A * (B - _)
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_le_mul_of_nonneg_left hlow ha.le,
    sq_nonneg (K.innerSupportFun m - A),hmid,
    mul_le_mul_of_nonneg_left hnorm hc.le,congrArg (fun b => A*b) htb]

/-- A positive modulus of convexity for F gives a positive ball summand. -/
theorem summand_of_strong (hn : 0 < n) (hK : (0 : E n) ∈ interior (K : Set (E n)))
    {c : ℝ} (hc : 0 < c) (hf : StrongConvexOn univ c (F K)) :
    ∃ (s : ℝ) (Y : ConvexBody (E n)), 0 < s ∧ K = Y + s • unitBall n := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let v₀ : U n := Classical.choice (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMaxOn (show (univ : Set (U n)).Nonempty from
    ⟨v₀,mem_univ _⟩) (continuous_innerSupportFun_sphere K).continuousOn
  let R := K.innerSupportFun v.val
  have hR : 0 < R := support_pos hK v
  let s := c / (2*R)
  have hs : 0 < s := div_pos hc (by positivity)
  let f (u : U n) := K.innerSupportFun u.val - s
  have he (u : U n) : ∃ y ∈ wulffShape f, ⟪y,u.val⟫ = f u := by
    obtain ⟨x,hx,hu⟩ := K.exists_mem_inner_eq_innerSupportFun u.val
    refine ⟨x - s • u.val,mem_wulffShape_iff.mpr ?_,?_⟩
    · intro z
      have h := tangent_bound hc hK hf u z hx hu
      have h' : c * (1 - ⟪u.val,z.val⟫) ≤
          2 * R * (K.innerSupportFun z.val - ⟪x,z.val⟫) :=
        h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hv (mem_univ u)) (by norm_num))
          (sub_nonneg.mpr (K.inner_le_innerSupportFun _ hx)))
      have hb : s * (1 - ⟪u.val,z.val⟫) ≤ K.innerSupportFun z.val - ⟪x,z.val⟫ := by
        unfold s
        rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (2*R)]
        exact h'
      rw [inner_sub_left,real_inner_smul_left]
      unfold f
      linarith only [hb]
    · rw [inner_sub_left,real_inner_smul_left,hu,real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp u.property,one_pow,mul_one]
  have hcont : Continuous f := (continuous_innerSupportFun_sphere K).sub continuous_const
  let Y : ConvexBody (E n) := ⟨wulffShape f,convex_wulffShape f,isCompact_wulffShape hcont,
    ⟨(he v₀).choose,(he v₀).choose_spec.1⟩⟩
  have heq (u : U n) : (Y + s • unitBall n).innerSupportFun u.val =
      K.innerSupportFun u.val := by
    have hy : Y.innerSupportFun u.val = f u := by
      obtain ⟨x,hx,he'⟩ := he u
      exact le_antisymm (innerSupportFun_le_iff.mpr fun _ h => mem_wulffShape_iff.mp h u)
        (he'.symm.trans_le (Y.inner_le_innerSupportFun _ hx))
    rw [innerSupportFun_add,innerSupportFun_smul hs.le,innerSupportFun_unitBall,hy,
      mem_sphere_zero_iff_norm.mp u.property,mul_one]
    exact sub_add_cancel _ _
  refine ⟨s,Y,hs,?_⟩
  exact le_antisymm (le_iff_forall_innerSupportFun_sphere_le.mpr fun u => (heq u).ge)
    (le_iff_forall_innerSupportFun_sphere_le.mpr fun u => (heq u).le)

end Dar.Rolling
