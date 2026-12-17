module

public import Dar.GenericOrigin
import Mathlib.Tactic.Module

@[expose] public section

/-!
# The translated differences of supporting faces

At a contact direction of R and Q the second face is enlarged from
the face of R to that of Q. The enlarged graph is compact. When R is
contained in Q the values remain convex, and a single arbitrarily small
change of origin removes zero from all of them.
-/

open Metric MeasureTheory Set ConvexBody Topology
open scoped RealInnerProductSpace Pointwise

namespace Dar.Difference

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The permitted displacements after the origin is moved to a. -/
def set (P Q R : ConvexBody V) (γ : ℝ) (a : V) (u : sphere (0 : V) 1) : Set V :=
  {d | ∃ x ∈ P, ⟪x,u.val⟫ = P.innerSupportFun u.val ∧
    ∃ y, ((y ∈ R ∧ ⟪y,u.val⟫ = R.innerSupportFun u.val) ∨
      (Q.innerSupportFun u.val = R.innerSupportFun u.val ∧ y ∈ Q ∧
        ⟪y,u.val⟫ = Q.innerSupportFun u.val)) ∧ d = x-y-γ • (y-a)}

/-- Normal component of every permitted displacement. -/
noncomputable def gap (P R : ConvexBody V) (γ : ℝ) (a : V) (u : sphere (0 : V) 1) : ℝ :=
  P.innerSupportFun u.val - (1+γ)*R.innerSupportFun u.val + γ*⟪a,u.val⟫

theorem continuous_gap (P R : ConvexBody V) (γ : ℝ) (a : V) :
    Continuous (gap P R γ a) :=
  ((Convex.continuous_innerSupportFun_sphere P).sub
    (continuous_const.mul (Convex.continuous_innerSupportFun_sphere R))).add
    (continuous_const.mul (continuous_const.inner continuous_subtype_val))

theorem inner_eq_gap (P Q R : ConvexBody V) (γ : ℝ) (a : V) (u : sphere (0 : V) 1)
    (z : V) (hz : z ∈ set P Q R γ a u) : ⟪u.val,z⟫ = gap P R γ a u := by
  obtain ⟨x,_,hx,y,hy,rfl⟩ := hz
  have hR : ⟪y,u.val⟫ = R.innerSupportFun u.val := by
    rcases hy with ⟨_,h⟩ | ⟨hq,_,h⟩
    · exact h
    · exact h.trans hq
  rw [real_inner_comm,inner_sub_left,inner_sub_left,real_inner_smul_left,inner_sub_left,hx,hR,gap]
  ring

theorem nonempty (P Q R : ConvexBody V) (γ : ℝ) (a : V) (u : sphere (0 : V) 1) :
    (set P Q R γ a u).Nonempty := by
  obtain ⟨x,hx,hx'⟩ := P.exists_mem_inner_eq_innerSupportFun u.val
  obtain ⟨y,hy,hy'⟩ := R.exists_mem_inner_eq_innerSupportFun u.val
  exact ⟨_,x,hx,hx',y,Or.inl ⟨hy,hy'⟩,rfl⟩

private theorem face_convex (P : ConvexBody V) (u : V) :
    Convex ℝ {x | x ∈ P ∧ ⟪x,u⟫ = P.innerSupportFun u} := by
  rintro x ⟨hx,h1⟩ y ⟨hy,h2⟩ b c hb hc he
  refine ⟨P.convex hx hy hb hc he,?_⟩
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,h1,h2,← add_mul,he,one_mul]

private theorem second_convex (Q R : ConvexBody V) (hRQ : (R : Set V) ⊆ Q) (u : V) :
    Convex ℝ {y | (y ∈ R ∧ ⟪y,u⟫ = R.innerSupportFun u) ∨
      (Q.innerSupportFun u = R.innerSupportFun u ∧ y ∈ Q ∧ ⟪y,u⟫ = Q.innerSupportFun u)} := by
  by_cases he : Q.innerSupportFun u = R.innerSupportFun u
  · convert face_convex Q u using 1
    ext y
    constructor
    · rintro (⟨hy,hy'⟩ | ⟨_,hy,hy'⟩)
      · exact ⟨hRQ hy,hy'.trans he.symm⟩
      · exact ⟨hy,hy'⟩
    · exact fun hy => Or.inr ⟨he,hy⟩
  · simpa only [he,false_and,or_false] using face_convex R u

theorem convex (P Q R : ConvexBody V) (γ : ℝ) (a : V) (hRQ : (R : Set V) ⊆ Q)
    (u : sphere (0 : V) 1) : Convex ℝ (set P Q R γ a u) := by
  rintro _ ⟨x,hx,hx',y,hy,rfl⟩ _ ⟨v,hv,hv',w,hw,rfl⟩ b c hb hc he
  have hxv := face_convex P u.val (show x ∈ _ from ⟨hx,hx'⟩) (show v ∈ _ from ⟨hv,hv'⟩) hb hc he
  have hyw := second_convex Q R hRQ u.val hy hw hb hc he
  refine ⟨_,hxv.1,hxv.2,_,hyw,?_⟩
  have ha : b • a + c • a = a := by rw [← add_smul,he,one_smul]
  calc
    _ = (b • x + c • v) - (b • y + c • w) -
        γ • ((b • y + c • w) - (b • a + c • a)) := by module
    _ = _ := by rw [ha]

variable [FiniteDimensional ℝ V]

/-- The two cases at a contact are both retained in the graph.
Consequently either choice passes to the limit along a subsequence. -/
theorem isCompact_graph (P Q R : ConvexBody V) (γ : ℝ) (a : V) :
    IsCompact {p : sphere (0 : V) 1 × V | p.2 ∈ set P Q R γ a p.1} := by
  let A := (univ : Set (sphere (0 : V) 1)) ×ˢ (P : Set V) ×ˢ ((R : Set V) ∪ Q)
  let B := {p : sphere (0 : V) 1 × V × V |
    ⟪p.2.1,p.1.val⟫ = P.innerSupportFun p.1.val ∧
      ((p.2.2 ∈ R ∧ ⟪p.2.2,p.1.val⟫ = R.innerSupportFun p.1.val) ∨
        (Q.innerSupportFun p.1.val = R.innerSupportFun p.1.val ∧ p.2.2 ∈ Q ∧
          ⟪p.2.2,p.1.val⟫ = Q.innerSupportFun p.1.val))}
  let F (p : sphere (0 : V) 1 × V × V) :=
    (p.1,p.2.1-p.2.2-γ • (p.2.2-a))
  have hA : IsCompact A :=
    isCompact_univ.prod (P.isCompact.prod (R.isCompact.union Q.isCompact))
  have hB : IsClosed B := by
    have hX : Continuous (fun p : sphere (0 : V) 1 × V × V => p.2.1) := by fun_prop
    have hY : Continuous (fun p : sphere (0 : V) 1 × V × V => p.2.2) := by fun_prop
    have hU : Continuous (fun p : sphere (0 : V) 1 × V × V => p.1.val) := by fun_prop
    have h (K : ConvexBody V) : Continuous
        (fun p : sphere (0 : V) 1 × V × V => K.innerSupportFun p.1.val) :=
      (Convex.continuous_innerSupportFun_sphere K).comp continuous_fst
    exact (isClosed_eq (hX.inner hU) (h P)).inter
      (((R.isClosed.preimage hY).inter (isClosed_eq (hY.inner hU) (h R))).union
        ((isClosed_eq (h Q) (h R)).inter
          ((Q.isClosed.preimage hY).inter (isClosed_eq (hY.inner hU) (h Q)))))
  have hF : Continuous F := by unfold F; fun_prop
  convert (hA.inter_right hB).image hF using 1
  ext ⟨u,z⟩
  constructor
  · rintro ⟨x,hx,hx',y,hy,he⟩
    have hy' : y ∈ (R : Set V) ∪ Q := hy.imp And.left (fun h => h.2.1)
    exact ⟨(u,x,y),⟨⟨mem_univ _,hx,hy'⟩,hx',hy⟩,Prod.ext rfl he.symm⟩
  · rintro ⟨⟨v,x,y⟩,⟨⟨_,hx,_⟩,hx',hy⟩,he⟩
    change (v,x-y-γ • (y-a)) = (u,z) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨x,hx,hx',y,hy,rfl⟩

/-- The origin can be chosen in any prescribed ball, simultaneously
for all unit directions and for both possible second faces. -/
theorem exists_origin (P Q R : ConvexBody V) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ a : V, ‖a‖ < ε ∧ ∀ u : sphere (0 : V) 1, (0 : V) ∉ set P Q R γ a u := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let bad (K : ConvexBody V) := {z : V | ∃ (u : sphere (0 : V) 1) (x y : V),
    x ∈ P ∧ y ∈ K ∧ ⟪x,u.val⟫ = P.innerSupportFun u.val ∧
    ⟪y,u.val⟫ = K.innerSupportFun u.val ∧ z = x-y}
  let D := bad ((1+γ) • R) ∪ bad ((1+γ) • Q)
  have hd : volume ((-γ)⁻¹ • D) = 0 := by
    rw [Measure.addHaar_smul,show volume D = 0 from measure_union_null
      (exceptional_measure_zero P _) (exceptional_measure_zero P _),mul_zero]
  have hns : ¬ ball (0 : V) ε ⊆ (-γ)⁻¹ • D := by
    intro h
    exact (measure_ball_pos volume (0 : V) hε).not_ge ((measure_mono h).trans_eq hd)
  obtain ⟨a,ha,hout⟩ := not_subset.mp hns
  refine ⟨a,mem_ball_zero_iff.mp ha,?_⟩
  rintro u ⟨x,hx,h1,y,hy,he⟩
  have hbad (K : ConvexBody V) (hyK : y ∈ K) (h2 : ⟪y,u.val⟫ = K.innerSupportFun u.val) :
      (-γ) • a ∈ bad ((1+γ) • K) := by
    refine ⟨u,x,(1+γ) • y,hx,?_,h1,?_,?_⟩
    · rw [← SetLike.mem_coe,coe_smul]
      exact smul_mem_smul_set hyK
    · rw [real_inner_smul_left,innerSupportFun_smul (by positivity),h2]
    · calc
        (-γ) • a = (x-y-γ • (y-a)) + (-γ) • a := by rw [← he,zero_add]
        _ = _ := by module
  apply hout
  refine mem_smul_set.mpr ⟨(-γ) • a,?_,inv_smul_smul₀ (neg_ne_zero.mpr hγ.ne') _⟩
  exact hy.imp (fun h => hbad R h.1 h.2) (fun h => hbad Q h.2.1 h.2.2)

end Dar.Difference
