module

public import Dar.SmoothSummand
public import Dar.FormLevelChart

@[expose] public section

/-!
# Smooth approximation of a support function

A finite net of points gives a maximum of linear functions. In forming
this maximum one binary operation at a time, replace the absolute
value of the difference by the norm of the pair consisting of the
difference and a small multiple of the argument. This preserves
sublinearity and positive homogeneity.
-/

open Set Metric ConvexBody Filter Topology
open scoped ContDiff Pointwise RealInnerProductSpace
namespace Dar.Boundary.Smoothing
open Competitor Forms.Projective.Pole

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def join (a b t : ℝ) := (a+b+Real.sqrt ((a-b)^2+t^2))/2

private theorem test (a b t p q : ℝ) (h : p^2+q^2 = 1) :
    (1+p)*a+(1-p)*b+q*t ≤ 2*join a b t := by
  let r := Real.sqrt ((a-b)^2+t^2)
  have hr : r^2 = (a-b)^2+t^2 := Real.sq_sqrt (by positivity)
  have h' : p*(a-b)+q*t ≤ r := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [hr]
    linear_combination ((a-b)^2+t^2)*h + (sq_nonneg (q*(a-b)-p*t))
  unfold join
  unfold r at h'
  linarith only [h']

private theorem active (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ p q : ℝ, p^2+q^2 = 1 ∧ 0 ≤ 1+p ∧ 0 ≤ 1-p ∧ 0 ≤ q ∧
      (1+p)*a+(1-p)*b+q*t = 2*join a b t := by
  let r := Real.sqrt ((a-b)^2+t^2)
  have hr : r^2 = (a-b)^2+t^2 := Real.sq_sqrt (by positivity)
  change ∃ p q : ℝ, _ ∧ _ ∧ _ ∧ _ ∧ _ = 2*((a+b+r)/2)
  rcases (show 0 ≤ r from Real.sqrt_nonneg _).eq_or_lt with h | h
  · have hab : a = b := by nlinarith [sq_nonneg t]
    exact ⟨1,0,by norm_num,by norm_num,by norm_num,le_rfl,by rw [hab,← h]; ring⟩
  refine ⟨(a-b)/r,t/r,?_,?_,?_,div_nonneg ht h.le,?_⟩
  · rw [div_pow,div_pow,← add_div,← hr,div_self (by positivity)]
  · rw [← neg_le_iff_add_nonneg,← neg_div,div_le_iff₀ h,one_mul]
    exact le_of_sq_le_sq (by rw [hr,neg_sq]; nlinarith) h.le
  · rw [sub_nonneg,div_le_iff₀ h]
    exact le_trans (le_of_sq_le_sq (by rw [hr]; nlinarith) h.le) (one_mul _).symm.le
  field_simp
  linarith only [hr]

private theorem subadd {a b c d e f t r s : ℝ} (ha : a ≤ c+e) (hb : b ≤ d+f)
    (ht : 0 ≤ t) (ht' : t ≤ r+s) : join a b t ≤ join c d r + join e f s := by
  obtain ⟨p,q,h₀,hp,hp',hq,h⟩ := active a b ht
  linarith only [h,test c d r p q h₀,test e f s p q h₀,
    mul_le_mul_of_nonneg_left ha hp,mul_le_mul_of_nonneg_left hb hp',
    mul_le_mul_of_nonneg_left ht' hq]

private theorem join_le {a b c t : ℝ} (ha : a ≤ c) (hb : b ≤ c)
    (ht : 0 ≤ t) : join a b t ≤ c+t/2 := by
  obtain ⟨p,q,he,hp,hp',hq,h⟩ := active a b ht
  have h₁ : q ≤ 1 := le_of_sq_le_sq (by nlinarith [sq_nonneg p]) zero_le_one
  linarith only [h,mul_le_mul_of_nonneg_left ha hp,mul_le_mul_of_nonneg_left hb hp',
    mul_le_mul_of_nonneg_right h₁ ht]

private theorem hom (a b t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    join (r*a) (r*b) (r*t) = r * join a b t := by
  rw [join,join,← mul_sub,mul_pow,mul_pow,← mul_add (r^2),Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq hr]
  ring

private theorem join_smooth {f g : V → ℝ} (hf : SmoothAway f) (hg : SmoothAway g)
    {δ : ℝ} (hd : 0 < δ) : SmoothAway fun x => join (f x) (g x) (δ*‖x‖) := by
  intro x hx
  have h : 0 < (f x-g x)^2+(δ*‖x‖)^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hd (norm_pos_iff.mpr hx)))
  exact (((hf x hx).add (hg x hx)).add
    (((((hf x hx).sub (hg x hx)).pow 2).add
      ((contDiffAt_const.mul (contDiffAt_id.norm ℝ hx)).pow 2)).sqrt h.ne')).div_const 2


private theorem finite_approx (K : ConvexBody V) {S : Set V} (hS : S.Finite)
    (hsub : S ⊆ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : V → ℝ, SmoothAway f ∧ (∀ x c, 0 ≤ c → f (c • x) = c * f x) ∧
      (∀ x y, f (x+y) ≤ f x+f y) ∧ (∀ x, ∀ z ∈ S, ⟪z,x⟫ ≤ f x) ∧
      ∀ x, f x ≤ K.innerSupportFun x + ε*‖x‖ := by
  classical
  induction S, hS using Set.Finite.induction_on generalizing ε with
  | empty =>
    obtain ⟨z,hz⟩ := K.nonempty
    refine ⟨innerSL ℝ z,fun _ _ => (innerSL ℝ z).contDiff.contDiffAt,?_,?_,by simp,?_⟩
    · intro x c _
      rw [map_smul,smul_eq_mul]
    · intro x y
      rw [map_add]
    exact fun x => (K.inner_le_innerSupportFun x hz).trans
      (le_add_of_nonneg_right (by positivity))
  | @insert z S _ _ ih =>
    obtain ⟨hz,hs⟩ := Set.insert_subset_iff.mp hsub
    obtain ⟨f,hf,hh,ha,hl,hu⟩ := ih hs (half_pos hε)
    let g : V → ℝ := innerSL ℝ z
    refine ⟨fun x => join (f x) (g x) (ε*‖x‖),join_smooth hf
      (fun _ _ => (innerSL ℝ z).contDiff.contDiffAt) hε,?_,?_,?_,?_⟩
    · intro x c hc
      dsimp only
      rw [hh x c hc,show g (c • x) = c*g x from real_inner_smul_right _ _ _,
        norm_smul,Real.norm_of_nonneg hc,mul_left_comm,hom _ _ _ hc]
    · intro x y
      exact subadd (ha _ _) (show g (x+y) = g x + g y from inner_add_right _ _ _).le (by positivity)
        (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hε.le)
    · rintro x w (rfl|hw)
      · change g x ≤ _
        linarith only [test (f x) (g x) (ε*‖x‖) (-1) 0 (by norm_num)]
      linarith only [hl x w hw,test (f x) (g x) (ε*‖x‖) 1 0 (by norm_num)]
    intro x
    have hzx : g x ≤ K.innerSupportFun x + ε/2 * ‖x‖ :=
      (K.inner_le_innerSupportFun x hz).trans (le_add_of_nonneg_right (by positivity))
    refine (join_le (hu x) hzx (t := ε*‖x‖) (by positivity)).trans_eq ?_
    ring

theorem exists_smooth [FiniteDimensional ℝ V] (K : ConvexBody V) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ConvexBody V, SmoothAway B.innerSupportFun ∧ dist B K < ε := by
  obtain ⟨S,hsub,hS,hcov⟩ := K.isCompact.finite_cover_balls (half_pos hε)
  obtain ⟨f,hf,hh,ha,hl,hu⟩ := finite_approx K hS hsub (half_pos hε)
  let B := ofInnerSupportFun f hh ha
  have he : B.innerSupportFun = f := innerSupportFun_ofInnerSupportFun f hh ha
  refine ⟨B,he.symm ▸ hf,?_⟩
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine lt_of_le_of_lt (csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_)
    (half_lt_self hε)
  rintro _ ⟨g,hg,rfl⟩
  let x := (InnerProductSpace.toDual ℝ V).symm g
  have hx : ‖x‖ ≤ 1 := by simpa [x] using mem_closedBall_zero_iff.mp hg
  have hxe : g = InnerProductSpace.toDual ℝ V x :=
    ((InnerProductSpace.toDual ℝ V).apply_symm_apply g).symm
  change |B.supportFun g - K.supportFun g| ≤ _
  rw [hxe,← innerSupportFun_eq_supportFun_toDual,← innerSupportFun_eq_supportFun_toDual,
    he,abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr ((hu x).trans (by gcongr; exact mul_le_of_le_one_right (half_pos hε).le hx)),sub_le_iff_le_add'.mpr (innerSupportFun_le_iff.mpr ?_)⟩
  intro z hz
  obtain ⟨w,hw,hd⟩ := mem_iUnion₂.mp (hcov hz)
  have hzw : ‖z-w‖ < ε/2 := by rwa [← dist_eq_norm]
  have h := (real_inner_le_norm (z-w) x).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hzw.le)
  rw [inner_sub_left] at h
  linarith only [h,hl x w hw]

end
end Dar.Boundary.Smoothing
