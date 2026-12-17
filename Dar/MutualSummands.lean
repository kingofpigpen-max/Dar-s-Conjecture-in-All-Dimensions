module

public import Dar.ControlsTranslate
public import Dar.SupportDefect

@[expose] public section

/-!
# Common summands from the two curvature bounds

Testing in degree n−2 and projecting onto planes shows that each
body has a positive multiple of the enlarged sum as a summand.
No location of the origins is prescribed.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Dar.Boundary
open Competitor

variable {n k : ℕ} [NeZero n] {K L A B Z : ConvexBody (E n)} {s t d : ℝ}

/-- A positive multiple of Z is a summand of K. -/
def HasPart (Z K : ConvexBody (E n)) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ Y : ConvexBody (E n), K = Y+a • Z

omit [NeZero n] in
theorem HasPart.unshift {a b : E n} (h : HasPart (b +ᵥ Z) (a +ᵥ K)) : HasPart Z K := by
  obtain ⟨c,hc,Y,he⟩ := h
  have hZ : c • (b +ᵥ Z) = (c • b) +ᵥ (c • Z) := by
    apply ConvexBody.ext
    rw [coe_smul,coe_vadd,coe_vadd,coe_smul]
    ext x
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨c • z,⟨_,hz,rfl⟩,(smul_add c b z).symm⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨b+z,⟨_,hz,rfl⟩,smul_add c b z⟩
  rw [hZ,add_comm Y,body_vadd_left,add_comm _ Y] at he
  refine ⟨c,hc,(c • b-a) +ᵥ Y,?_⟩
  rw [body_vadd_left,sub_eq_neg_add,← vadd_vadd,←he,neg_vadd_vadd]

theorem Controls.parts (h : Controls K L A B d) (hn : 2 ≤ n)
    (hi : (interior (K : Set (E n))).Nonempty) (hj : (interior (L : Set (E n))).Nonempty)
    (hs : 0 < s) (he : K = A+s • unitBall n) (ht : 0 < t) (hf : L = B+t • unitBall n)
    (hd : 0 < d) :
    HasPart (K+L+d • unitBall n) K ∧ HasPart (K+L+d • unitBall n) L := by
  obtain _|_|j := n
  · omega
  · omega
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := hj
  have h₁ : (0 : E (j+2)) ∈ interior (↑(-x +ᵥ K) : Set (E (j+2))) := by
    rw [coe_vadd,interior_vadd]
    exact ⟨x,hx,neg_add_cancel x⟩
  have h₂ : (0 : E (j+2)) ∈ interior (↑(-y +ᵥ L) : Set (E (j+2))) := by
    rw [coe_vadd,interior_vadd]
    exact ⟨y,hy,neg_add_cancel y⟩
  have he' : -x +ᵥ K = (-x +ᵥ A)+s • unitBall (j+2) := by rw [he,body_vadd_left]
  have hf' : -y +ᵥ L = (-y +ᵥ B)+t • unitBall (j+2) := by rw [hf,body_vadd_left]
  obtain ⟨a,b,ha,hb,hK,hL⟩ := Ellipsoid.testOrder_of_controls hn h₁ h₂ hs he' ht hf' hd
    (h.translate hn ⟨x,hx⟩ ⟨y,hy⟩ (-x) (-y))
  rw [body_vadd_sum,body_vadd_left] at hK hL
  exact ⟨HasPart.unshift (a := -x) (b := -x + -y) ⟨a/2,half_pos ha,hK.summand ha h₁⟩,
    HasPart.unshift (a := -y) (b := -x + -y) ⟨b/2,half_pos hb,hL.summand hb h₂⟩⟩

end Dar.Boundary
