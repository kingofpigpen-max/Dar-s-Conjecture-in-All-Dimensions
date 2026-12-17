module

public import Dar.MixedTests
public import Dar.MatchedRows

@[expose] public section

/-!
# Matrix entries of normalized horizontal derivatives

The whole row is recovered from scalar tests against a basis of the
horizontal subspace and a basis of the ambient space extending it.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

namespace Dar.Sections

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D D' : Set X} {f g : X → ℝ} {G G' : X → X}
  {E : Submodule ℝ X} {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X}
  {α C c : ℝ}

theorem adapted {J : Type*} [Fintype J] (e : OrthonormalBasis J ℝ E) :
    ∃ (u : Finset X) (b : OrthonormalBasis u ℝ X), ∀ i, ∃ j, b j = (e i).val := by
  obtain ⟨u,b,hs,he⟩ := (e.orthonormal.comp_linearIsometry E.subtypeₗᵢ).toSubtypeRange.exists_orthonormalBasis_extension
  exact ⟨u,b,fun i => ⟨⟨(e i).val,hs ⟨i,rfl⟩⟩,by rw [he]⟩⟩

theorem entries_tendsto {J I : Type*} [Fintype J] [Fintype I] (e : OrthonormalBasis J ℝ E)
    (b : OrthonormalBasis I ℝ X) {T : ι → X →L[ℝ] E} {U : X →L[ℝ] E}
    (ht : ∀ i j, Tendsto (fun p => ⟪T p (b i),e j⟫) l (𝓝 ⟪U (b i),e j⟫)) :
    Tendsto T l (𝓝 U) := by
  let A : (X →L[ℝ] E) →ₗ[ℝ] I → J → ℝ :=
    { toFun := fun F i j => ⟪F (b i), e j⟫
      map_add' := by intros; ext; simp [inner_add_left]
      map_smul' := by intros; ext; simp [real_inner_smul_left] }
  have ha : Function.Injective A := by
    intro F H hh
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    apply e.repr.injective
    ext j
    change e.repr (F (b i)) j = e.repr (H (b i)) j
    rw [e.repr_apply_apply,e.repr_apply_apply,real_inner_comm,real_inner_comm (H _) _]
    exact congrFun (congrFun hh i) j
  apply (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr ha)).isInducing.tendsto_nhds_iff.mpr
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ht i j

noncomputable def normalized (E : Submodule ℝ X) (G : X → X) (h : ι → ℝ)
    (L : ι → X ≃L[ℝ] X) (i : ι) (x : X) : X →L[ℝ] E :=
  (Real.sqrt (h i))⁻¹ • E.orthogonalProjectionOnto.comp
    ((fderiv ℝ G (L i x)).comp (L i).toContinuousLinearMap)

theorem normalized_horizontal {i : ι}
    (hr : Round E (Q D f 0 (h i)) (h i) α C (L i)) (hp : 0 < h i) (x : X) (v : E) :
    normalized E G h L i x v.val = row E (fderiv ℝ G (L i x)) v := by
  simp only [normalized,row,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,hr.horizontal _ v.property,map_smul,
    inv_smul_smul₀ (Real.sqrt_pos.mpr hp).ne',Submodule.subtypeL_apply]

theorem normalized_deriv {i : ι} {x : X} (hd : DifferentiableAt ℝ G (L i x)) :
    HasFDerivAt (horizontal E G h L i) (normalized E G h L i x) x :=
  (E.orthogonalProjectionOnto.hasFDerivAt.comp x
    (hd.hasFDerivAt.comp x (L i).hasFDerivAt)).const_smul (Real.sqrt (h i))⁻¹

variable [MeasurableSpace X] [BorelSpace X]

namespace Scale
variable (s : Scale l E D f G h L α C)
include s
open MixedDerivative

theorem partial_eq (v : E) (w : X) {K : Set X} (hk : IsCompact K) {U : Set X}
    (hu : IsOpen U) (hs : U ⊆ K) :
    ∀ᶠ z in full l (volume.restrict U),
      partial₂ (potential f h L z.1) w v.val z.2 = ⟪normalized E G h L z.1 z.2 w,v⟫ := by
  rw [full_iff]
  apply tendsto_const_nhds.congr'
  filter_upwards [s.slope_horizontal v hk,s.ae_diff hk] with i hi hd
  symm
  apply measure_eq_zero_iff_ae_notMem.mpr
  apply (ae_restrict_iff' hu.measurableSet).mpr
  filter_upwards [hd] with x hx hxu
  apply not_not.mpr
  have he : MixedDerivative.slope (potential f h L i) v.val =ᶠ[𝓝 x] fun y => ⟪horizontal E G h L i y,v⟫ := by
    filter_upwards [hu.mem_nhds hxu] with y hy
    exact hi y (hs hy)
  let P := (InnerProductSpace.toDual ℝ E) v
  have hg := P.hasFDerivAt.comp x (normalized_deriv (E:=E) (h:=h) (hx (hs hxu)))
  have he' : MixedDerivative.slope (potential f h L i) v.val =ᶠ[𝓝 x] P ∘ horizontal E G h L i :=
    he.mono fun y hy => hy.trans (real_inner_comm _ _)
  change lineDeriv ℝ (MixedDerivative.slope _ _) x w = _
  rw [he'.lineDeriv_eq,hg.differentiableAt.lineDeriv_eq_fderiv,hg.fderiv]
  exact real_inner_comm _ _

end Scale
end Dar.Sections
