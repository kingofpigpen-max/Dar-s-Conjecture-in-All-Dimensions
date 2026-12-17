module

public import Dar.SectionComparison
public import Dar.SectionTransport
public import Dar.SectionRowLimit
public import Dar.SectionRow

@[expose] public section

/-!
# Three sections at a common supporting plane

A displacement is measured from the contact of the chosen supporting
plane. The normal used to match the three points may vary. Its common
kernel is pulled back by the same linear map in all three sections.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

namespace Dar.Sections

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D D' : Set X} {f g : X → ℝ} {G G' : X → X}
  {E : Submodule ℝ X} {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X}
  {α C c : ℝ}

open Module

structure Contact (X Y : Type*) where
  domain : Set X
  height : X → ℝ
  gradient : X → X
  point : Y → X

namespace Contact

variable {Y : Type*} {p q r : Contact X Y} {B : Set Y}

noncomputable def block (E : Submodule ℝ X) (p : Contact X Y) :=
  row E (fderiv ℝ p.gradient 0)

def Aligned (B : Set Y) (E : Submodule ℝ X) (p q r : Contact X Y) : Prop :=
  ∀ y ∈ B, p.point y = midpoint ℝ (q.point y) (r.point y) ∧
    p.gradient (p.point y) = q.gradient (q.point y) ∧
    p.gradient (p.point y) = r.gradient (r.point y) ∧
    ∃ N : Submodule ℝ X, finrank ℝ X ≤ finrank ℝ E + finrank ℝ N ∧
      (∀ v ∈ N, fderiv ℝ p.gradient (p.point y) v = 0) ∧
      (∀ v ∈ N, fderiv ℝ q.gradient (q.point y) v = 0) ∧
      (∀ v ∈ N, fderiv ℝ r.gradient (r.point y) v = 0)

private theorem kill {N : Submodule ℝ X} {i : ι} {x : X}
    (hn : ∀ v ∈ N, fderiv ℝ G x v = 0) (v : X)
    (hv : v ∈ N.map (L i).symm.toLinearEquiv.toLinearMap) :
    normalized E G h L i ((L i).symm x) v = 0 := by
  obtain ⟨w,hw,rfl⟩ := hv
  change normalized E G h L i ((L i).symm x) ((L i).symm w) = 0
  simp [normalized,hn w hw]

variable [Nonempty Y]

theorem Aligned.normalized_at (ha : Aligned B E p q r) {i : ι} {x : X}
    (hx : L i x ∈ p.point '' B) (h : ι → ℝ) :
    let y := matched B p.point q.point (L i) x
    let z := matched B p.point r.point (L i) x
    x = midpoint ℝ y z ∧
    horizontal E p.gradient h L i x = horizontal E q.gradient h L i y ∧
    horizontal E p.gradient h L i x = horizontal E r.gradient h L i z ∧
    ∃ N : Submodule ℝ X, finrank ℝ X ≤ finrank ℝ E + finrank ℝ N ∧
      (∀ v ∈ N, normalized E p.gradient h L i x v = 0) ∧
      (∀ v ∈ N, normalized E q.gradient h L i y v = 0) ∧
      (∀ v ∈ N, normalized E r.gradient h L i z v = 0) := by
  let b := Function.invFunOn p.point B (L i x)
  have hb : b ∈ B := Function.invFunOn_mem hx
  have he : p.point b = L i x := Function.invFunOn_eq hx
  have he' : x = (L i).symm (p.point b) := by rw [he]; simp
  obtain ⟨hm,hq,hr,N,hn,h₁,h₂,h₃⟩ := ha b hb
  change x = midpoint ℝ ((L i).symm (q.point b)) ((L i).symm (r.point b)) ∧ _
  refine ⟨?_,?_,?_,N.map (L i).symm.toLinearEquiv.toLinearMap,?_,?_,kill h₂,kill h₃⟩
  · rw [he',hm,midpoint_eq_smul_add,midpoint_eq_smul_add,map_smul,map_add]
  · simp only [matched,horizontal,ContinuousLinearEquiv.apply_symm_apply]
    rw [he] at hq
    rw [hq]
  · simp only [matched,horizontal,ContinuousLinearEquiv.apply_symm_apply]
    rw [he] at hr
    rw [hr]
  · rwa [LinearEquiv.finrank_map_eq]
  · rw [he']
    exact kill h₁

variable [MeasurableSpace X] [BorelSpace X]

structure Regular (p : Contact X Y) (E : Submodule ℝ X) : Prop where
  profile : Profile p.domain p.height p.gradient
  mean : SmallMean p.domain p.height (fderiv ℝ p.gradient) 0
  unit : IsUnit (p.block E)

structure Dense (p : Contact X Y) (B : Set Y) : Prop where
  meas : MeasurableSet (p.point '' B)
  zero : 0 ∈ p.point '' B
  mean : SmallMean p.domain p.height ((p.point '' B).indicator fun _ => (1:ℝ)) 0

def Enters (J K : Set X) (B : Set Y) (p q : Contact X Y) (M : X ≃L[ℝ] X) :=
  ∀ b ∈ B, M.symm (p.point b) ∈ J → M.symm (q.point b) ∈ K

omit [Nonempty Y] in
theorem Dense.full_at {J : Set X} (hd : p.Dense B)
    (s : Scale l E p.domain p.height p.gradient h L α C) (hj : IsCompact J) (ho : J ⊆ strip E α) :
    ∀ᶠ v in full l (volume.restrict J), L v.1 v.2 ∈ p.point '' B :=
  s.full_image hd.meas hd.zero hd.mean hj ho

end Contact
end Dar.Sections
