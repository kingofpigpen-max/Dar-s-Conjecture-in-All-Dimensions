module

public import Dar.LevelCosts
public import Dar.GaussPeriods
public import Dar.FormParametrization

@[expose] public section

/-!
# Closed forms in ambient coordinates

Pull a form on an open subset of the unit sphere back by radial
projection. The resulting alternating form, evaluated on the unit
sphere, defines an exterior vector in a fixed Euclidean space.
-/

open TauCeti Module TopologicalSpace MeasureTheory Set Filter Metric exteriorPower
open scoped Manifold RealInnerProductSpace ContDiff Topology

namespace Dar.Vanishing

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m k : ℕ} [Fact (finrank ℝ V = m+1)] {A B : Opens (RadialSphere V)}
open NormedSpace

open Classical in
def radial (u : RadialSphere V) (x : V) : RadialSphere V :=
  if h : x = 0 then u else ⟨NormedSpace.normalize x,mem_sphere_zero_iff_norm.mpr
    (norm_normalize_eq_one_iff.mpr h)⟩

omit [FiniteDimensional ℝ V] in
theorem radial_self (u v : RadialSphere V) : radial u v = v := by
  rw [radial,dite_eq_right (ne_zero_of_mem_unit_sphere v)]
  apply Subtype.ext
  simp [NormedSpace.normalize,norm_eq_of_mem_sphere v]

omit [FiniteDimensional ℝ V] in
theorem radial_smooth (u : RadialSphere V) {x : V} (hx : x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, V) (𝓡 m) ∞ (radial u) x := by
  let D : Opens V := ⟨{0}ᶜ,isClosed_singleton.isOpen_compl⟩
  let f : D → V := fun y => NormedSpace.normalize y.val
  have hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ f := by
    intro y
    refine (contMDiffAt_subtype_iff (f := NormedSpace.normalize)).mpr ?_
    have hy : y.val ≠ 0 := y.property
    exact (((contDiffAt_id.norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul
      contDiffAt_id).contMDiffAt
  have he : (fun y : D => radial u y.val) = Set.codRestrict f (sphere (0 : V) 1)
      (fun y => mem_sphere_zero_iff_norm.mpr (norm_normalize_eq_one_iff.mpr y.property)) := by
    funext y
    rw [radial,dite_eq_right (show y.val ≠ 0 from y.property)]
    rfl
  apply (contMDiffAt_subtype_iff (U := D) (x := ⟨x,hx⟩) (f := radial u)).mp
  rw [he]
  exact hf.codRestrict_sphere _ _

open Classical in
def project (a : A) (x : V) : A :=
  if h : radial a.val x ∈ A then ⟨radial a.val x,h⟩ else a

omit [FiniteDimensional ℝ V] in
theorem project_eq (a : A) (u : RadialSphere V) (hu : u ∈ A) :
    project a u = ⟨u,hu⟩ := by
  simp [project,radial_self,hu]

omit [FiniteDimensional ℝ V] in
theorem project_smooth (a : A) {u : RadialSphere V} (hu : u ∈ A) :
    ContMDiffAt 𝓘(ℝ, V) (𝓡 m) ∞ (project a) u.val := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have h := radial_smooth (m := m) a.val (ne_zero_of_mem_unit_sphere u)
  apply h.congr_of_eventuallyEq
  have ho := h.continuousAt.eventually (A.isOpen.eventually_mem
    (show radial a.val u ∈ A by rwa [radial_self]))
  filter_upwards [ho] with x hx
  change radial a.val x ∈ A at hx
  simp [project,hx]
def pull (a : A) (η : closedForms (𝓡 m) A k) : V → (V [⋀^Fin k]→L[ℝ] ℝ) :=
  mpullback 𝓘(ℝ, V) (𝓡 m) (project a) η.val

omit [FiniteDimensional ℝ V] in
theorem pull_smooth (a : A) (η : closedForms (𝓡 m) A k)
    {u : RadialSphere V} (hu : u ∈ A) : ContDiffAt ℝ ∞ (pull a η) u.val := by
  have h := ContMDiffAt.mpullback_form («ω» := (η.val : RoughForm (𝓡 m) A ℝ k))
    (η.val.contMDiff _) (project_smooth (m := m) a hu) (by simp)
  exact contDiffWithinAt_univ.mp (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
    (h.contMDiffWithinAt (s := univ)))

open Classical in
def normalVector (η : closedForms (𝓡 m) A k) (u : RadialSphere V) : ⋀[ℝ]^k V :=
  if h : Nonempty A then (alternatingFormEquiv V k).symm
    (pull (Classical.choice h) η u.val) else 0

theorem normalVector_continuous (η : closedForms (𝓡 m) A k) :
    ContinuousOn (normalVector η) A := by
  intro u hu
  have hn : Nonempty A := ⟨⟨u,hu⟩⟩
  unfold normalVector
  simp only [dite_eq_left hn]
  exact ((alternatingFormEquiv V k).symm.toLinearMap.continuous_of_finiteDimensional.continuousAt.comp
    ((pull_smooth (Classical.choice hn) η hu).continuousAt.comp
      continuous_subtype_val.continuousAt)).continuousWithinAt
omit [FiniteDimensional ℝ V] in
include m in
theorem project_restrict (i : A ≤ B) (a : A) (b : B) {u : RadialSphere V} (hu : u ∈ A) :
    Opens.inclusion i ∘ project a =ᶠ[𝓝 u.val] project b := by
  have h := radial_smooth (m := m) a.val (ne_zero_of_mem_unit_sphere u)
  have ho := h.continuousAt.eventually (A.isOpen.eventually_mem
    (show radial a.val u ∈ A by rwa [radial_self]))
  filter_upwards [ho,isClosed_singleton.isOpen_compl.mem_nhds (show u.val ∈ ({0}ᶜ : Set V) from ne_zero_of_mem_unit_sphere u)] with x hx hne
  change radial a.val x ∈ A at hx
  have he : radial b.val x = radial a.val x := by
    rw [radial,radial,dite_eq_right (show x ≠ 0 from hne),dite_eq_right (show x ≠ 0 from hne)]
  apply Subtype.ext
  simp [project,he,hx,show radial a.val x ∈ B from i hx]

theorem normalVector_restrict (i : A ≤ B) (η : closedForms (𝓡 m) B k)
    {u : RadialSphere V} (hu : u ∈ A) :
    normalVector (closedForms.mpullback (Opens.inclusion i) (contMDiff_inclusion i) k η) u =
      normalVector η u := by
  have ha : Nonempty A := ⟨⟨u,hu⟩⟩
  have hb : Nonempty B := ⟨⟨u,i hu⟩⟩
  rw [normalVector,normalVector,dite_eq_left ha,dite_eq_left hb]
  apply congrArg (alternatingFormEquiv V k).symm
  have hp := (project_smooth (m := m) (Classical.choice ha) hu).mdifferentiableAt (by simp)
  have hi := (contMDiff_inclusion (I := 𝓡 m) (n := ∞) i).mdifferentiable (by simp)
  have he := mpullback_comp_at hp (hi _) (η.val : RoughForm (𝓡 m) B ℝ k)
  unfold pull
  rw [closedForms.coe_mpullback,SmoothForm.coe_mpullback]
  exact he.symm.trans ((project_restrict (m := m) i (Classical.choice ha)
    (Classical.choice hb) hu).mpullback_eq (I := 𝓘(ℝ,V)) _)

end

end Dar.Vanishing
