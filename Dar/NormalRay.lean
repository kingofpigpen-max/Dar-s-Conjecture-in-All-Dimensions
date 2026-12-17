module

public import Dar.NormalGlue

@[expose] public section

/-!
# Pullbacks along rays

Normalize the argument of a local deformation of the sphere before
pulling back a form. If each segment remains in the cone of the open
set, the resulting form has the prescribed periods on a neighborhood
of the compact set. Extension by an exact perturbation gives a global
representative on the original open set.
-/

open TauCeti Module Set Metric Filter TopologicalSpace NormedSpace
open scoped Manifold ContDiff Topology

namespace Dar.Vanishing

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m k : ℕ} [Fact (finrank ℝ V = m+1)] {A B : Opens (RadialSphere V)}
  {S : Set (RadialSphere V)} {x : V}

def radialCone (A : Opens (RadialSphere V)) : Set V :=
  {x | ∃ u ∈ A, ∃ c : ℝ, 0 < c ∧ x = c • u.val}

omit [FiniteDimensional ℝ V] in
theorem mem_radialCone {u : RadialSphere V} (hu : u ∈ A) : u.val ∈ radialCone A :=
  ⟨u,hu,1,zero_lt_one,(one_smul _ _).symm⟩

omit [FiniteDimensional ℝ V] in
theorem radialCone_ne_zero (h : x ∈ radialCone A) : x ≠ 0 := by
  obtain ⟨u,_,c,hc,rfl⟩ := h
  exact smul_ne_zero hc.ne' (ne_zero_of_mem_unit_sphere u)

omit [FiniteDimensional ℝ V] in
theorem radialCone_val (u : RadialSphere V) (h : x ∈ radialCone A) : radial u x ∈ A := by
  obtain ⟨v,hv,c,hc,rfl⟩ := h
  have he : radial u (c • v.val) = v := by
    rw [radial,dite_eq_right (smul_ne_zero hc.ne' (ne_zero_of_mem_unit_sphere v))]
    apply Subtype.ext
    exact (normalize_smul_of_pos hc _).trans
      (normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere v))
  exact he.symm ▸ hv

omit [FiniteDimensional ℝ V] in
theorem project_val (a : A) (h : x ∈ radialCone A) :
    (project a x).val.val = NormedSpace.normalize x := by
  rw [project,dite_eq_left (radialCone_val a.val h)]
  change (radial a.val x).val = _
  rw [radial,dite_eq_right (radialCone_ne_zero h)]

omit [FiniteDimensional ℝ V] in
include m in
theorem radialCone_open (A : Opens (RadialSphere V)) : IsOpen (radialCone A) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hd := radialCone_ne_zero hx
  obtain ⟨u,hu,-⟩ := (show x ∈ radialCone A from hx)
  have h := (radial_smooth (m := m) u hd).continuousAt
  filter_upwards [h.eventually (A.isOpen.eventually_mem (radialCone_val u hx)),
    isOpen_ne.eventually_mem hd] with y hy hne
  refine ⟨radial u y,hy,‖y‖,norm_pos_iff.mpr hne,?_⟩
  rw [radial,dite_eq_right hne]
  exact (norm_smul_normalize y).symm

omit [FiniteDimensional ℝ V] in
theorem project_smooth_cone (a : A) (h : x ∈ radialCone A) :
    ContMDiffAt 𝓘(ℝ,V) (𝓡 m) ∞ (project a) x := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  apply (radial_smooth a.val (radialCone_ne_zero h)).congr_of_eventuallyEq
  filter_upwards [(radialCone_open (m := m) A).eventually_mem h] with y hy
  simp [project,radialCone_val a.val hy]

omit [FiniteDimensional ℝ V] in
theorem pull_smooth_cone (a : A) (η : closedForms (𝓡 m) A k) (h : x ∈ radialCone A) :
    ContDiffAt ℝ ∞ (pull a η) x := by
  have he := ContMDiffAt.mpullback_form («ω» := (η.val : RoughForm (𝓡 m) A ℝ k))
    (η.val.contMDiff _) (project_smooth_cone (m := m) a h) (by simp)
  exact contDiffWithinAt_univ.mp (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
    (he.contMDiffWithinAt (s := univ)))

omit [FiniteDimensional ℝ V] in
theorem pull_closed_cone (a : A) (η : closedForms (𝓡 m) A k) (h : x ∈ radialCone A) :
    extDeriv (pull a η) x = 0 := by
  have hd : mextDeriv η.val.val = 0 := (mem_closedForms _ _).mp η.prop
  have he := mpullback_mextDeriv_at ((project_smooth_cone (m:=m) a h).of_le (m:=2) (by simp))
    ((η.val.isSmoothForm.of_le (m:=1) (by norm_num)).contMDiff _)
  rw [mextDeriv_eq_extDeriv,hd,mpullback_zero] at he
  exact he.symm

def rayVector (a : A) (η : closedForms (𝓡 m) A k) (ψ : V → V) (u : RadialSphere V) :=
  (alternatingFormEquiv V k).symm ((pull a η (ψ u.val)).compContinuousLinearMap
    (fderiv ℝ (ψ ∘ NormedSpace.normalize) u.val))

theorem rayVector_pullback (a : A) (η : closedForms (𝓡 m) A k) {ψ : V → V}
    {u : RadialSphere V} (hu : u ∈ B) (hd : ContDiffAt ℝ ∞ ψ u.val)
    (hc : ψ u.val ∈ radialCone A)
    (hf : ContMDiff (𝓡 m) (𝓡 m) ∞ (fun y : B => project a (ψ y.val.val))) :
    normalVector (closedForms.mpullback _ hf k η) u = rayVector a η ψ u := by
  have hn : Nonempty B := ⟨⟨u,hu⟩⟩
  let b : B := Classical.choice hn
  let f := fun y : B => project a (ψ y.val.val)
  let g := ψ ∘ NormedSpace.normalize
  have he : f ∘ project b =ᶠ[𝓝 u.val] project a ∘ g := by
    filter_upwards [(radialCone_open (m := m) B).eventually_mem (mem_radialCone hu)]
      with x hx
    simp only [f,g,Function.comp_apply,project_val b hx]
  have hg : g u.val = ψ u.val := by
    unfold g
    rw [Function.comp_apply,
      normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere u)]
  have h₁ := (project_smooth (m:=m) b hu).mdifferentiableAt (by simp)
  have h₂ := hf.mdifferentiable (by simp) (project b u.val)
  have h₃ : DifferentiableAt ℝ g u.val := by
    have hu' : DifferentiableAt ℝ NormedSpace.normalize u.val := by
      have hno := ne_zero_of_mem_unit_sphere u
      exact ((differentiableAt_id.norm ℝ hno).inv (norm_ne_zero_iff.mpr hno)).smul differentiableAt_id
    apply DifferentiableAt.comp _ _ hu'
    rw [normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere u)]
    exact hd.differentiableAt (by simp)
  have h₄ := (project_smooth_cone (m:=m) a (show g u.val ∈ radialCone A by rwa [hg])).mdifferentiableAt
    (by simp)
  rw [normalVector,dite_eq_left hn,rayVector]
  apply congrArg (alternatingFormEquiv V k).symm
  unfold pull
  rw [closedForms.coe_mpullback,SmoothForm.coe_mpullback]
  refine (mpullback_comp_at h₁ h₂ η.val.val).symm.trans ?_
  refine (he.mpullback_eq (I:=𝓘(ℝ,V)) η.val.val).trans ?_
  refine (mpullback_comp_at h₃.mdifferentiableAt h₄ η.val.val).trans ?_
  apply ContinuousAlternatingMap.ext
  intro w
  rw [mpullback_apply,mfderiv_eq_fderiv,hg]
  rfl

set_option maxHeartbeats 700000 in
theorem ray_representative (a : A) (η : closedForms (𝓡 m) A k) (hk : 1 ≤ k)
    (hs : IsCompact S) (hS : S ⊆ A) {ψ : V → V}
    (hd : ∀ u : RadialSphere V, ContDiffAt ℝ ∞ ψ u.val)
    (hc : ∀ u ∈ S, ∀ t ∈ Icc (0:ℝ) 1, (1-t) • u.val+t • ψ u.val ∈ radialCone A) :
    ∃ φ : closedForms (𝓡 m) A k, periods (𝓡 m) A hk φ = periods (𝓡 m) A hk η ∧
      EqOn (normalVector φ) (rayVector a η ψ) S := by
  let g := fun q : unitInterval × RadialSphere V =>
    (1-q.1.val) • q.2.val+q.1.val • ψ q.2.val
  have hd' : Continuous (fun u : RadialSphere V => ψ u.val) :=
    continuous_iff_continuousAt.mpr fun u =>
      (hd u).continuousAt.comp continuous_subtype_val.continuousAt
  have hgc : Continuous g := by
    have h₁ := hd'.comp (continuous_snd (X:=unitInterval))
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul h₁)
  let D := Prod.snd '' (g ⁻¹' (radialCone A)ᶜ)
  have hD : IsClosed D := isClosedMap_snd_of_compactSpace _
    ((radialCone_open (m:=m) A).isClosed_compl.preimage hgc)
  let B : Opens (RadialSphere V) := ⟨(A : Set _) ∩ Dᶜ,A.isOpen.inter hD.isOpen_compl⟩
  have i : B ≤ A := fun _ h => h.1
  have hB : S ⊆ B := by
    intro u hu
    refine ⟨hS hu,?_⟩
    rintro ⟨⟨t,v⟩,ht,rfl⟩
    exact ht (hc v hu t.val t.property)
  let G := fun q : unitInterval × B => g (q.1,q.2.val)
  have hG (q : unitInterval × B) : G q ∈ radialCone A := by
    by_contra hn
    exact q.2.property.2 ⟨(q.1,q.2.val),hn,rfl⟩
  have he (x : B) : G (1,x) = ψ x.val.val := by
    change (1-(1:ℝ)) • x.val.val + (1:ℝ) • ψ x.val.val = _
    rw [sub_self,zero_smul,one_smul,zero_add]
  have hp (x : B) : ψ x.val.val ∈ radialCone A := he x ▸ hG (1,x)
  let f := fun y : B => project a (ψ y.val.val)
  have hf : ContMDiff (𝓡 m) (𝓡 m) ∞ f := by
    intro x
    have h : ContMDiff (𝓡 m) 𝓘(ℝ,V) ∞ (fun y : B => y.val.val) :=
      contMDiff_coe_sphere.comp contMDiff_subtype_val
    exact (project_smooth_cone (m:=m) a (hp x)).comp x ((hd x.val).contMDiffAt.comp x (h x))
  have hh : ContinuousMap.Homotopic (⟨f,hf.continuous⟩ : C(B,A))
      ⟨Opens.inclusion i,continuous_inclusion i⟩ := by
    apply ContinuousMap.Homotopic.symm
    refine ⟨{ toFun := fun q => project a (G q)
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · have hg' : Continuous G := hgc.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))
      exact continuous_iff_continuousAt.mpr fun q =>
        (project_smooth_cone (m:=m) a (hG q)).continuousAt.comp hg'.continuousAt
    · intro x
      change project a ((1-(0:ℝ)) • x.val.val + (0:ℝ) • ψ x.val.val) = Opens.inclusion i x
      rw [sub_zero,one_smul,zero_smul,add_zero,project_eq a x.val (i x.property)]
    · intro x
      rw [he]
      rfl
  have hz := periods_naturality (𝓡 m) (𝓡 m) hf hk η
  rw [singularMap_homotopic k hh] at hz
  obtain ⟨φ,hφ,hf'⟩ := normal_glue i hk η _ hz hs hB
  exact ⟨φ,hφ,fun u hu => (hf' hu).trans
    (rayVector_pullback a η (hB hu) (hd u) (hp ⟨u,hB hu⟩) hf)⟩

end
end Dar.Vanishing
