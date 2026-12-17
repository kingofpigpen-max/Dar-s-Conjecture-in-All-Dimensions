module

public import Dar.FormLpReflection

@[expose] public section

/-!
# Coordinates adapted to reflection

Project any basis and its coordinate functionals onto both
eigenspaces. The resulting family can contain zero vectors,
but still resolves the identity. The same construction works
for the differentiating directions and for either degree of forms.
-/

open Module Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace

namespace Dar.Forms.Halfspace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Frame (R : V →L[ℝ] V) (ι : Type*) [Fintype ι] where
  sign : ι → ℝ
  ray : ι → V
  coord : ι → V →L[ℝ] ℝ
  square : ∀ i, sign i * sign i = 1
  direction : ∀ i, R (ray i) = sign i • ray i
  parity : ∀ i x, coord i (R x) = sign i * coord i x
  resolve : ∀ x, ∑ i, coord i x • ray i = x

namespace Frame

variable (R : V →L[ℝ] V) (h : ∀ x, R (R x) = x)

def split (s : ℝ) : V →L[ℝ] V :=
  (2:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ V + s • R)

theorem split_apply (s : ℝ) (x : V) :
    split R s x = (2:ℝ)⁻¹ • (x+s • R x) := rfl

include h in
theorem split_parity {s : ℝ} (hs : s*s = 1) (x : V) :
    split R s (R x) = s • split R s x := by
  rw [split_apply,split_apply,h,smul_comm s,smul_add s,smul_smul s s,hs,one_smul,add_comm]

include h in
theorem split_direction {s : ℝ} (hs : s*s = 1) (x : V) :
    R (split R s x) = s • split R s x := by
  refine Eq.trans ?_ (split_parity R h hs x)
  rw [split_apply,split_apply,map_smul,map_add,map_smul]

include h in
theorem split_idem {s : ℝ} (hs : s*s = 1) (x : V) :
    split R s (split R s x) = split R s x := by
  rw [split_apply,split_direction R h hs,smul_smul,hs,one_smul]
  module

def coeffSign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_sq (b : Bool) : coeffSign b * coeffSign b = 1 := by
  cases b <;> norm_num [coeffSign]

variable [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]

include h in
def ofBasis (b : Basis ι ℝ V) : Frame R (Bool × ι) where
  sign i := coeffSign i.1
  ray i := split R (coeffSign i.1) (b i.2)
  coord i := (b.coord i.2).toContinuousLinearMap.comp (split R (coeffSign i.1))
  square i := sign_sq i.1
  direction i := split_direction R h (sign_sq i.1) _
  parity i x := by
    rw [ContinuousLinearMap.comp_apply,split_parity R h (sign_sq _),
      map_smul,smul_eq_mul]
    rfl
  resolve x := by
    rw [Fintype.sum_prod_type]
    have he (c : Bool) :
        ∑ i, (b.coord i) (split R (coeffSign c) x) • split R (coeffSign c) (b i) =
          split R (coeffSign c) x := by
      simp_rw [← map_smul,← map_sum,Basis.coord_apply,b.sum_repr,split_idem R h (sign_sq c)]
    change ∑ c : Bool, ∑ i, (b.coord i) (split R (coeffSign c) x) •
      split R (coeffSign c) (b i) = x
    simp_rw [he]
    rw [Fintype.sum_bool,split_apply,split_apply]
    norm_num [coeffSign]
    module

end Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (e : E)

def directionFrame : Frame (reflectionMap e) (Bool × Fin (finrank ℝ E)) :=
  Frame.ofBasis (reflectionMap e) (fun _ => Submodule.reflection_reflection _ _)
    (Module.finBasis ℝ E)

def formFrame (k : ℕ) : Frame (pullCLM (reflectionMap e) k)
    (Bool × Fin (finrank ℝ (Form E k))) :=
  Frame.ofBasis (pullCLM (reflectionMap e) k) (fun a => by
    ext v
    have h : reflectionMap e ∘ reflectionMap e ∘ v = v :=
      funext fun _ => Submodule.reflection_reflection _ _
    change a (reflectionMap e ∘ reflectionMap e ∘ v) = a v
    rw [h]) (Module.finBasis ℝ (Form E k))

end

end Dar.Forms.Halfspace
