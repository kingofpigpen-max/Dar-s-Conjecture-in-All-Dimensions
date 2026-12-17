module

public import Dar.MutualSummands

@[expose] public section

/-!
# A segment of summands with both normalized bodies in its interior

Each body retains a ball summand after a sufficiently small positive
multiple of the other is removed. In the normalized coordinates
the two removals can be made with the same coefficient.
-/

open Set ConvexBody
open scoped Pointwise

namespace Dar.Boundary.Chart
open Competitor

variable {n : ℕ} {A B K L : ConvexBody (E n)} {s t w : ℝ}

private theorem reserve (hs : 0 < s) (he : K = A+s • unitBall n)
    (hl : HasPart L K) :
    ∃ a : ℝ, 0 < a ∧ ∀ b : ℝ, 0 < b → b < a →
      ∃ Y : ConvexBody (E n), K = (Y+(s/2) • unitBall n)+b • L := by
  obtain ⟨a,ha,C,hc⟩ := hl
  refine ⟨a/2,half_pos ha,fun b hb hb' =>
    ⟨(1/2:ℝ) • A+(1/2:ℝ) • C+(a/2-b) • L,?_⟩⟩
  apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
  intro u
  have h₁ := congrArg (fun X : ConvexBody (E n) => X.innerSupportFun u.val) he
  have h₂ := congrArg (fun X : ConvexBody (E n) => X.innerSupportFun u.val) hc
  simp only [innerSupportFun_add,innerSupportFun_smul hs.le,innerSupportFun_smul ha.le,
    innerSupportFun_smul hb.le,innerSupportFun_smul (half_pos hs).le,
    innerSupportFun_smul (sub_nonneg.mpr hb'.le),
    innerSupportFun_smul (by norm_num : (0:ℝ) ≤ 1/2)] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

private theorem endpoint {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < s) (he : K = A+s • unitBall n) (hl : HasPart L K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 < u → u < 1 → u < δ →
      ∃ (P Y : ConvexBody (E n)) (d : ℝ), 0 < d ∧ P = Y+d • unitBall n ∧
        ∀ v : U n, P.innerSupportFun v.val =
          (K.innerSupportFun v.val/a-u*(L.innerSupportFun v.val/b))/(1-u) := by
  obtain ⟨c,hc,hr⟩ := reserve hs he hl
  refine ⟨c*b/a,by positivity,?_⟩
  intro u hu hu' hi
  have hi' : u*a/b < c := (div_lt_iff₀ hb).mpr ((lt_div_iff₀ ha).mp hi)
  obtain ⟨Y,hY⟩ := hr _ (by positivity) hi'
  let q := (a*(1-u))⁻¹
  have hq : 0 < q := inv_pos.mpr (mul_pos ha (sub_pos.mpr hu'))
  refine ⟨q • Y+(q*(s/2)) • unitBall n,q • Y,q*(s/2),by positivity,rfl,?_⟩
  intro v
  rw [hY]
  simp only [innerSupportFun_add,innerSupportFun_smul hq.le,
    innerSupportFun_smul (by positivity : 0 ≤ q*(s/2)),
    innerSupportFun_smul (half_pos hs).le,
    innerSupportFun_smul (by positivity : 0 ≤ u*a/b)]
  unfold q
  have hn := (sub_pos.mpr hu').ne'
  field_simp
  ring

theorem section_family (hw : w ∈ Ioo (0:ℝ) 1)
    (hs : 0 < s) (he : K = A+s • unitBall n) (ht : 0 < t) (hf : L = B+t • unitBall n)
    (hl : HasPart L K) (hm : HasPart K L) :
    ∃ (P Q Y Z : ConvexBody (E n)) (a b x y : ℝ),
      0 < a ∧ P = Y+a • unitBall n ∧ 0 < b ∧ Q = Z+b • unitBall n ∧
      0 < x ∧ x < y ∧ y < 1 ∧
      K = (1-w) • ((1-x) • P+x • Q) ∧ L = w • ((1-y) • P+y • Q) := by
  have hp := sub_pos.mpr hw.2
  have hq := hw.1
  obtain ⟨c,hc,hc'⟩ := endpoint hp hq hs he hl
  obtain ⟨d,hd,hd'⟩ := endpoint hq hp ht hf hm
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min one_pos (lt_min hc hd))
  obtain ⟨hu₁,hu₂,hu₃⟩ := lt_min_iff.mp hu' |>.imp_right lt_min_iff.mp
  obtain ⟨P,Y,a,ha,hP,hp'⟩ := hc' u hu hu₁ hu₂
  obtain ⟨Q,Z,b,hb,hQ,hq'⟩ := hd' u hu hu₁ hu₃
  let x := u/(1+u)
  let y := 1/(1+u)
  have hx : 0 < x := div_pos hu (by positivity)
  have hxy : x < y := div_lt_div_of_pos_right hu₁ (by positivity)
  have hy : y < 1 := (div_lt_iff₀ (by positivity : 0 < 1+u)).mpr (by linarith)
  refine ⟨P,Q,Y,Z,a,b,x,y,ha,hP,hb,hQ,hx,hxy,hy,?_,?_⟩
  · apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
    intro v
    rw [innerSupportFun_smul hp.le,innerSupportFun_add,
      innerSupportFun_smul (sub_nonneg.mpr (hxy.trans hy).le),innerSupportFun_smul hx.le,hp',hq']
    unfold x
    have hn := (sub_pos.mpr hu₁).ne'
    field_simp
    ring
  · apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
    intro v
    rw [innerSupportFun_smul hq.le,innerSupportFun_add,
      innerSupportFun_smul (sub_nonneg.mpr hy.le),innerSupportFun_smul (hx.trans hxy).le,hp',hq']
    unfold y
    have hn := (sub_pos.mpr hu₁).ne'
    field_simp
    ring

end Dar.Boundary.Chart
