module

public import Dar.BoundaryCost
public import Mathlib.Topology.Sion

@[expose] public section

/-!
# A common position for all boundary tests

Use the functions of position given by the deficits as the second
variable in Sion's theorem. Evaluation is then continuous in this
variable for the product topology. No topology on the test functions
themselves is needed.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise

namespace Dar.Boundary
open Competitor

/-- A family of continuous convex functions closed under convex
combinations has a common nonpositive point as soon as each member
has one on the same compact convex domain. -/
theorem common_nonpos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Set V} {Y : Set (V → ℝ)} (hne : X.Nonempty) (hX : IsCompact X)
    (hx : Convex ℝ X) (hy : Convex ℝ Y)
    (hc : ∀ y ∈ Y, Continuous y) (hv : ∀ y ∈ Y, ConvexOn ℝ X y)
    (h : ∀ y ∈ Y, ∃ x ∈ X, y x ≤ 0) :
    ∃ x ∈ X, ∀ y ∈ Y, y x ≤ 0 := by
  classical
  by_contra! hbad
  let U (y : Y) := {x | 0 < y.val x}
  have hU : X ⊆ ⋃ y, U y := by
    intro x hxm
    obtain ⟨y,hym,hp⟩ := hbad x hxm
    exact mem_iUnion.mpr ⟨⟨y,hym⟩,hp⟩
  obtain ⟨t,ht⟩ := hX.elim_finite_subcover U
    (fun y => isOpen_lt continuous_const (hc y.val y.property)) hU
  let S : Set (V → ℝ) := Subtype.val '' (t : Set Y)
  have hs : S ⊆ Y := by rintro _ ⟨y,_,rfl⟩; exact y.property
  have hpos : ∀ x ∈ X, ∃ y ∈ S, 0 < y x := by
    intro x hxm
    obtain ⟨y,hyt,hyp⟩ := mem_iUnion₂.mp (ht hxm)
    exact ⟨y.val,⟨y,hyt,rfl⟩,hyp⟩
  have he (x : V) : ConcaveOn ℝ Y (fun y => y x) := ⟨hy,fun _ _ _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨y,hym,hypos⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite
    (f := fun x y => y x) hne hX
    (fun y hm => (hc y hm).continuousOn.lowerSemicontinuousOn)
    (fun y hm => (hv y hm).quasiconvexOn) hy
    (fun x _ => (continuous_apply x).continuousOn.upperSemicontinuousOn)
    (fun x _ => (he x).quasiconcaveOn) hx (t.finite_toSet.image Subtype.val) hs hpos
  obtain ⟨x,hxm,hx'⟩ := h y hym
  exact (hypos x hxm).not_ge hx'

variable {n : ℕ} {C K L X : ConvexBody (E n)} {μ ν : Measure (U n × E n)}
  {F G H : U n × E n → ℝ} {A B D δ s : ℝ}

private def mix (a b : ℝ) (F G : U n × E n → ℝ) (z : U n × E n) :=
  a * F z + b * G z

private theorem test_mix (hF : Test F) (hG : Test G) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Test (mix a b F G) := by
  refine ⟨(continuous_const.mul hF.cont).add (continuous_const.mul hG.cont),?_,?_⟩
  · exact fun z => add_nonneg (mul_nonneg ha (hF.nonneg z)) (mul_nonneg hb (hG.nonneg z))
  · exact fun u => ((hF.convex u).smul ha).add ((hG.convex u).smul hb)

variable [NeZero n]

private theorem integral_mix (hn : 2 ≤ n) (hC : (interior (C : Set (E n))).Nonempty)
    (hm : μ ≤ joint C) (hF : Test F) (hG : Test G) (a b : ℝ)
    {φ : U n × E n → U n × E n} (hφ : Continuous φ) :
    (∫ z, mix a b F G (φ z) ∂μ) = a * (∫ z, F (φ z) ∂μ) + b * (∫ z, G (φ z) ∂μ) := by
  have hf : Integrable (fun z => F (φ z)) μ := integrable_joint hn hC hm (hF.cont.comp hφ)
  have hg : Integrable (fun z => G (φ z)) μ := integrable_joint hn hC hm (hG.cont.comp hφ)
  unfold mix
  rw [integral_add (hf.const_mul a) (hg.const_mul b),integral_const_mul,integral_const_mul]

private theorem cost_mix (hn : 2 ≤ n) (hC : (interior (C : Set (E n))).Nonempty)
    (hj : joint C = μ + ν) {F' G' : U n × E n → ℝ} (hF : Test F) (hG : Test G)
    (hF' : Test F') (hG' : Test G') (a b : ℝ) (p : E n × E n) :
    cost μ ν (mix a b F F') (mix a b G G') p =
      a * cost μ ν F G p + b * cost μ ν F' G' p := by
  unfold cost
  rw [integral_mix hn hC ((Measure.le_add_right le_rfl).trans_eq hj.symm)
        hF hF' a b (φ := fun z => (z.1,z.2+p.1)) (by fun_prop),
      integral_mix hn hC ((Measure.le_add_left le_rfl).trans_eq hj.symm)
        hG hG' a b (φ := fun z => (z.1,z.2+p.2)) (by fun_prop)]
  ring

/-- One feasible position realizes the boundary inequality for all
compatible triples of tests. The coefficients are kept separate so
the statement is independent of the normalization of the quotient. -/
theorem common_position (hn : 2 ≤ n) (hC : (0 : E n) ∈ interior (C : Set (E n)))
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L) (hj : joint C = μ + ν)
    (hX : (0 : E n) ∈ interior (X : Set (E n))) (hd : 0 ≤ δ)
    (h : ∀ F G H : U n × E n → ℝ, Test F → Test G → Test H →
      (∀ (u : U n) (x y : E n), H (u,x+y) ≤ F (u,x) + G (u,y)) →
      ∃ p ∈ positions K L C,
        D * (∫ z, H (z.1,z.2 - s • z.1.val) ∂joint X) + δ * cost μ ν F G p ≤
          A * (∫ z, F z ∂joint K) + B * (∫ z, G z ∂joint L)) :
    ∃ p ∈ positions K L C, ∀ F G H : U n × E n → ℝ, Test F → Test G → Test H →
      (∀ (u : U n) (x y : E n), H (u,x+y) ≤ F (u,x) + G (u,y)) →
        D * (∫ z, H (z.1,z.2 - s • z.1.val) ∂joint X) + δ * cost μ ν F G p ≤
          A * (∫ z, F z ∂joint K) + B * (∫ z, G z ∂joint L) := by
  let φ (z : U n × E n) := (z.1,z.2 - s • z.1.val)
  let R (F G H : U n × E n → ℝ) := D * (∫ z, H (φ z) ∂joint X) -
    (A * (∫ z, F z ∂joint K) + B * (∫ z, G z ∂joint L))
  let f (F G H : U n × E n → ℝ) (p : E n × E n) := R F G H + δ * cost μ ν F G p
  let Y : Set (E n × E n → ℝ) := {g | ∃ F G H : U n × E n → ℝ, Test F ∧ Test G ∧ Test H ∧
    (∀ (u : U n) (x y : E n), H (u,x+y) ≤ F (u,x) + G (u,y)) ∧ g = f F G H}
  have hc : (interior (C : Set (E n))).Nonempty := ⟨0,hC⟩
  have hk := hc.mono (interior_mono (hi.subset.trans inter_subset_left))
  have hl := hc.mono (interior_mono (hi.subset.trans inter_subset_right))
  have hx : (interior (X : Set (E n))).Nonempty := ⟨0,hX⟩
  have hy : Convex ℝ Y := by
    rintro _ ⟨F,G,H,hf,hg,hh,hu,rfl⟩ _ ⟨F',G',H',hf',hg',hh',hu',rfl⟩ a b ha hb _
    refine ⟨mix a b F F',mix a b G G',mix a b H H',test_mix hf hf' ha hb,
      test_mix hg hg' ha hb,test_mix hh hh' ha hb,?_,?_⟩
    · intro u x y
      unfold mix
      linarith only [mul_le_mul_of_nonneg_left (hu u x y) ha,
        mul_le_mul_of_nonneg_left (hu' u x y) hb]
    · funext p
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,f,R]
      rw [cost_mix hn hc hj hf hg hf' hg' a b p,
        integral_mix hn hx le_rfl hh hh' a b (φ := φ) (by unfold φ; fun_prop),
        integral_mix hn hk le_rfl hf hf' a b (φ := fun z => z) continuous_id,
        integral_mix hn hl le_rfl hg hg' a b (φ := fun z => z) continuous_id]
      ring
  have hcont : ∀ g ∈ Y, Continuous g := by
    rintro _ ⟨F,G,H,hf,hg,_,_,rfl⟩
    exact continuous_const.add (continuous_const.mul (continuous_cost hn hc hj hf.cont hg.cont))
  have hconv : ∀ g ∈ Y, ConvexOn ℝ (positions K L C) g := by
    rintro _ ⟨F,G,H,hf,hg,_,_,rfl⟩
    refine ⟨positions_convex K L C,?_⟩
    intro p _ q _ a b ha hb hab
    have hu := (convex_cost hn hc hj hf hg).2 (mem_univ p) (mem_univ q) ha hb hab
    simp only [f,smul_eq_mul] at hu ⊢
    linarith only [mul_le_mul_of_nonneg_left hu hd,congrArg (fun c => c * R F G H) hab]
  have hpoint : ∀ g ∈ Y, ∃ p ∈ positions K L C, g p ≤ 0 := by
    rintro _ ⟨F,G,H,hf,hg,hh,hu,rfl⟩
    obtain ⟨p,hp,he⟩ := h F G H hf hg hh hu
    refine ⟨p,hp,?_⟩
    unfold f R φ
    linarith only [he]
  obtain ⟨p,hp,he⟩ := common_nonpos ⟨0,positions_zero hi⟩
    (positions_compact K L (interior_subset hC)) (positions_convex K L C) hy hcont hconv hpoint
  refine ⟨p,hp,fun F G H hf hg hh hu => ?_⟩
  have hfin := he (f F G H) ⟨F,G,H,hf,hg,hh,hu,rfl⟩
  unfold f R φ at hfin
  linarith only [hfin]

end Dar.Boundary
