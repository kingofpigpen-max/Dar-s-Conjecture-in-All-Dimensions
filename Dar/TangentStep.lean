module

public import Dar.SeparatingField
public import Dar.Difference
public import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public section

/-!
# A tangent step into the positive superlevel

Normalize the straight displacement of a direction along the tangent
field chosen at that direction. An unsuccessful step of positive length
would have a nonpositive pairing with a difference of two support points,
one chosen at the initial direction and the other at the final direction.
These conditions define a compact set which misses step length zero.
-/

open Set Filter Metric Topology ConvexBody
open scoped RealInnerProductSpace

namespace Dar.Difference

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "S" => sphere (0 : V) 1

variable (W : C(sphere (0 : V) 1,V)) (ht : ∀ u : sphere (0 : V) 1, ⟪u.val,W u⟫ = 0)

/-- The displacement has scalar product one with its initial direction. -/
theorem step_ne_zero (t : ℝ) (u : S) (ht : ∀ v : S, ⟪v.val,W v⟫ = 0) :
    u.val + t • W u ≠ 0 := by
  have he : ⟪u.val,u.val + t • W u⟫ = 1 := by
    rw [inner_add_right,real_inner_smul_right,ht,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp u.property]
    simp
  intro hz
  rw [hz,inner_zero_right] at he
  exact zero_ne_one he

/-- The normalized straight step from u in the direction W(u). -/
noncomputable def step (t : ℝ) (u : S) : S :=
  ⟨NormedSpace.normalize (u.val + t • W u),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (step_ne_zero W t u ht))⟩

theorem step_val (t : ℝ) (u : S) :
    (step W ht t u).val = NormedSpace.normalize (u.val + t • W u) := rfl

@[simp] theorem step_zero (u : S) : step W ht 0 u = u := by
  apply Subtype.ext
  rw [step_val,zero_smul,add_zero,NormedSpace.normalize,mem_sphere_zero_iff_norm.mp u.property,
    inv_one,one_smul]

theorem continuous_step :
    Continuous (fun p : ℝ × S => step W ht p.1 p.2) := by
  have h : Continuous (fun p : ℝ × S => p.2.val + p.1 • W p.2) :=
    (continuous_subtype_val.comp continuous_snd).add
      (continuous_fst.smul (W.continuous.comp continuous_snd))
  exact (Continuous.subtype_mk
    ((h.norm.inv₀ fun p => norm_ne_zero_iff.mpr (step_ne_zero W p.1 p.2 ht)).smul h) _)

theorem continuous_step_at (t : ℝ) : Continuous (step W ht t) :=
  (continuous_step W ht).comp (continuous_const.prodMk continuous_id)

variable {P Q R : ConvexBody V} {γ : ℝ} {a : V}

private theorem failed_step {t : ℝ} (htp : 0 < t) (hγ : 0 < γ)
    {u : S} (h₀ : 0 ≤ gap P R γ a u) (h₁ : gap P R γ a (step W ht t u) ≤ 0)
    {x y : V} (hx : x ∈ P) (hx' : ⟪x,u.val⟫ = P.innerSupportFun u.val)
    (hy : y ∈ R) (hy' : ⟪y,(step W ht t u).val⟫ = R.innerSupportFun (step W ht t u).val) :
    ⟪W u,x-y-γ • (y-a)⟫ ≤ 0 := by
  let z := x-y-γ • (y-a)
  have hpre : 0 ≤ ⟪u.val,z⟫ := by
    unfold z
    rw [real_inner_comm,inner_sub_left,inner_sub_left,real_inner_smul_left,inner_sub_left,hx']
    unfold gap at h₀
    linarith only [h₀,mul_le_mul_of_nonneg_left (R.inner_le_innerSupportFun u.val hy)
      (show 0 ≤ 1+γ by positivity)]
  have hpost : ⟪(step W ht t u).val,z⟫ ≤ 0 := by
    unfold z
    rw [real_inner_comm,inner_sub_left,inner_sub_left,real_inner_smul_left,inner_sub_left,hy']
    unfold gap at h₁
    linarith only [h₁,P.inner_le_innerSupportFun (step W ht t u).val hx]
  rw [step_val,NormedSpace.normalize,real_inner_smul_left,inner_add_left,
    real_inner_smul_left] at hpost
  have hn := inv_pos.mpr (norm_pos_iff.mpr (step_ne_zero W t u ht))
  exact nonpos_of_mul_nonpos_right ((le_add_of_nonneg_left hpre).trans
    (nonpos_of_mul_nonpos_right hpost hn)) htp

variable [FiniteDimensional ℝ V]

local notation "B" => ℝ × S × V × V

private def obstruction (P R : ConvexBody V) (γ : ℝ) (a : V) : Set B :=
  ((Icc (0:ℝ) 1) ×ˢ (univ : Set S) ×ˢ (P : Set V) ×ˢ (R : Set V)) ∩
  {p : B | 0 ≤ gap P R γ a p.2.1 ∧ gap P R γ a (step W ht p.1 p.2.1) ≤ 0 ∧
    ⟪p.2.2.1,p.2.1.val⟫ = P.innerSupportFun p.2.1.val ∧
    ⟪p.2.2.2,(step W ht p.1 p.2.1).val⟫ = R.innerSupportFun (step W ht p.1 p.2.1).val ∧
    ⟪W p.2.1,p.2.2.1-p.2.2.2-γ • (p.2.2.2-a)⟫ ≤ 0}

private theorem compact_obstruction (P R : ConvexBody V) (γ : ℝ) (a : V) :
    IsCompact (obstruction W ht P R γ a) := by
  have hu : Continuous (fun p : B => p.2.1) := continuous_fst.comp continuous_snd
  have hv : Continuous (fun p : B => step W ht p.1 p.2.1) :=
    (continuous_step W ht).comp (continuous_fst.prodMk hu)
  have hx : Continuous (fun p : B => p.2.2.1) := by fun_prop
  have hy : Continuous (fun p : B => p.2.2.2) := by fun_prop
  have hd : Continuous (fun p : B => p.2.2.1-p.2.2.2-γ • (p.2.2.2-a)) := by fun_prop
  have hW : Continuous (fun p : B => ⟪W p.2.1,p.2.2.1-p.2.2.2-γ • (p.2.2.2-a)⟫) :=
    (W.continuous.comp hu).inner hd
  have hf := continuous_gap P R γ a
  refine (isCompact_Icc.prod (isCompact_univ.prod (P.isCompact.prod R.isCompact))).inter_right ?_
  exact (isClosed_le continuous_const (hf.comp hu)).inter
    ((isClosed_le (hf.comp hv) continuous_const).inter
      ((isClosed_eq (hx.inner (continuous_subtype_val.comp hu))
        ((Convex.continuous_innerSupportFun_sphere P).comp hu)).inter
        ((isClosed_eq (hy.inner (continuous_subtype_val.comp hv))
          ((Convex.continuous_innerSupportFun_sphere R).comp hv)).inter
          (isClosed_le hW (continuous_const (y := (0 : ℝ)))))))

/-- A common positive interval of step lengths moves the closed
superlevel into the open superlevel. The interval including zero
preserves the open superlevel. -/
theorem exists_step (P Q R : ConvexBody V) {γ : ℝ} (hγ : 0 < γ) (a : V)
    (W : C(S,V)) (ht : ∀ u : S, ⟪u.val,W u⟫ = 0) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ u, |gap P R γ a u| ≤ d → ∀ z ∈ set P Q R γ a u, d ≤ ⟪W u,z⟫) :
    ∃ s : ℝ, 0 < s ∧
      (∀ t ∈ Ioc (0:ℝ) s, ∀ u, 0 ≤ gap P R γ a u → 0 < gap P R γ a (step W ht t u)) ∧
      (∀ t ∈ Icc (0:ℝ) s, ∀ u, 0 < gap P R γ a u → 0 < gap P R γ a (step W ht t u)) := by
  have hpos : ∀ p ∈ obstruction W ht P R γ a, 0 < p.1 := by
    rintro ⟨t,u,x,y⟩ ⟨⟨ht',_,hx,hy⟩,h₀,h₁,hx',hy',hz⟩
    change 0 < t
    refine lt_of_le_of_ne ht'.1 fun h => ?_
    subst t
    simp only [step_zero] at h₁ hy'
    have hgap : |gap P R γ a u| ≤ d := by
      rw [le_antisymm h₁ h₀,abs_zero]
      exact hd.le
    exact (hd.trans_le (hsep u hgap _ ⟨x,hx,hx',y,Or.inl ⟨hy,hy'⟩,rfl⟩)).not_ge hz
  obtain ⟨b,hb,hmin⟩ := (compact_obstruction W ht P R γ a).exists_forall_le'
    continuous_fst.continuousOn hpos
  let s := min 1 (b/2)
  have hs : 0 < s := lt_min zero_lt_one (half_pos hb)
  have hstep (t : ℝ) (h : t ∈ Ioc (0:ℝ) s) (u : S) (h₀ : 0 ≤ gap P R γ a u) :
      0 < gap P R γ a (step W ht t u) := by
    by_contra! h₁
    obtain ⟨x,hx,hx'⟩ := P.exists_mem_inner_eq_innerSupportFun u.val
    obtain ⟨y,hy,hy'⟩ := R.exists_mem_inner_eq_innerSupportFun (step W ht t u).val
    have hz := failed_step W ht h.1 hγ h₀ h₁ hx hx' hy hy'
    have he : (t,u,x,y) ∈ obstruction W ht P R γ a :=
      ⟨⟨⟨h.1.le,h.2.trans (min_le_left _ _)⟩,mem_univ _,hx,hy⟩,h₀,h₁,hx',hy',hz⟩
    exact ((h.2.trans (min_le_right _ _)).trans_lt (half_lt_self hb)).not_ge (hmin _ he)
  refine ⟨s,hs,hstep,?_⟩
  rintro t ⟨h₀,h₁⟩ u hu
  rcases h₀.eq_or_lt with rfl | hp
  · rwa [step_zero]
  exact hstep t ⟨hp,h₁⟩ u hu.le

/-- A strict push at one level also reaches every sufficiently close
higher level. No monotonicity of the gap in the parameter is needed. -/
theorem push_higher (P R : ConvexBody V) (γ : ℝ) (a : V)
    (W : C(S,V)) (ht : ∀ u : S, ⟪u.val,W u⟫ = 0) {s : ℝ}
    (hstep : ∀ u, 0 ≤ gap P R γ a u → 0 < gap P R γ a (step W ht s u)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ' ∈ Ioo γ (γ+δ), ∀ u, 0 ≤ gap P R γ a u →
      0 < gap P R γ' a (step W ht s u) := by
  have hk : IsCompact {u | 0 ≤ gap P R γ a u} :=
    (isClosed_le continuous_const (continuous_gap P R γ a)).isCompact
  have hu : Continuous (fun p : ℝ × S => step W ht s p.2) :=
    (continuous_step_at W ht s).comp continuous_snd
  have hg : Continuous (fun p : ℝ × S => gap P R p.1 a (step W ht s p.2)) :=
    (((Convex.continuous_innerSupportFun_sphere P).comp hu).sub
      ((continuous_const.add continuous_fst).mul
        ((Convex.continuous_innerSupportFun_sphere R).comp hu))).add
      (continuous_fst.mul (continuous_const.inner (continuous_subtype_val.comp hu)))
  have h : ∀ᶠ b in 𝓝 γ, ∀ u ∈ {u | 0 ≤ gap P R γ a u},
      0 < gap P R b a (step W ht s u) := by
    apply hk.eventually_forall_of_forall_eventually
    intro u h
    exact (hg.tendsto (γ,u)).eventually (lt_mem_nhds (hstep u h))
  obtain ⟨δ,hδ,h'⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ,hδ,fun b hb => h' ?_⟩
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hb.1)]
  linarith only [hb.2]

end Dar.Difference
