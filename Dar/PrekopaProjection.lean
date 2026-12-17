module

public import Dar.PrekopaWeight

@[expose] public section

/-!
# Projection of regular matrix weights

Iterate the one-dimensional argument in product coordinates. An
orthonormal basis transfers the result to a Euclidean fiber of
arbitrary finite dimension, including dimension zero.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Dar.Prekopa.Weight

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ X]

private abbrev Rn (n : ℕ) := Fin n → ℝ

private noncomputable def split (n : ℕ) : Rn (n+1) ≃L[ℝ] ℝ × Rn n :=
  LinearEquiv.toContinuousLinearEquiv {
    toEquiv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).toEquiv
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

omit [FiniteDimensional ℝ E] in
private theorem split_integral (n : ℕ) (f : Rn (n+1) → Operator E)
    (hi : Integrable (fun p : ℝ × Rn n => f ((split n).symm p))) :
    (∫ z, f z) = ∫ y, ∫ t, f ((split n).symm (t,y)) := by
  have hp : MeasurePreserving (split n) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he := hp.integral_comp (split n).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun p => f ((split n).symm p))
  simp only [ContinuousLinearEquiv.symm_apply_apply] at he
  exact he.trans (integral_prod_symm _ hi)

private theorem pi_marginal {n : ℕ} {O : Set (X × Rn n)} {g : X × Rn n → Operator E}
    (h : Weight O g) : Weight (Prod.fst '' O) (fun x => ∫ y, g (x,y)) := by
  induction n with
  | zero =>
    let e := (ContinuousLinearEquiv.prodUnique ℝ X (Rn 0)).symm
    have hs : Prod.fst '' O = e ⁻¹' O := by
      ext x
      change x ∈ Prod.fst '' O ↔ e x ∈ O
      constructor
      · rintro ⟨⟨x,y⟩,h,rfl⟩
        change (x,(e x).2) ∈ O
        rwa [← Subsingleton.elim y (e x).2]
      · exact fun hx => ⟨e x,hx,rfl⟩
    have hv : (volume : Measure (Rn 0)).real univ = 1 := by
      simp [Measure.real,volume_pi]
    have hg : (fun x => ∫ y, g (x,y)) = g ∘ e := by
      ext x
      rw [integral_unique,hv,one_smul]
      rfl
    rw [hs,hg]
    exact h.reindex e
  | succ n ih =>
    let f := (ContinuousLinearEquiv.refl ℝ X).prodCongr (split n).symm
    let j := (ContinuousLinearEquiv.prodAssoc ℝ X (Rn n) ℝ).trans
      ((ContinuousLinearEquiv.refl ℝ X).prodCongr (ContinuousLinearEquiv.prodComm ℝ (Rn n) ℝ))
    let e := j.trans f
    have hs : Prod.fst '' O = Prod.fst '' (Prod.fst '' (e ⁻¹' O)) := by
      ext x
      constructor
      · rintro ⟨⟨x,y⟩,hy,rfl⟩
        refine ⟨(x,(split n y).2),⟨((x,(split n y).2),(split n y).1),?_,rfl⟩,rfl⟩
        change (x,(split n).symm (split n y)) ∈ O
        rwa [ContinuousLinearEquiv.symm_apply_apply]
      · rintro ⟨_,⟨⟨⟨x,y⟩,t⟩,hy,rfl⟩,rfl⟩
        exact ⟨(x,(split n).symm (t,y)),hy,rfl⟩
    have hg : (fun x => ∫ y, g (x,y)) = fun x => ∫ y, Prekopa.slice (g ∘ e) (x,y) := by
      funext x
      exact split_integral n (fun z => g (x,z)) ((h.reindex f).fiber_integrable x)
    rw [hs,hg]
    exact ih (h.reindex e).slice

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {O : Set (X × Y)} {g : X × Y → Operator E}

theorem marginal (h : Weight O g) : Weight (Prod.fst '' O) (fun x => ∫ y, g (x,y)) := by
  let n := Module.finrank ℝ Y
  let b := stdOrthonormalBasis ℝ Y
  let p := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let e : Y ≃L[ℝ] Rn n := b.repr.toContinuousLinearEquiv.trans p
  have hp : MeasurePreserving p volume volume := PiLp.volume_preserving_ofLp (Fin n)
  have he : MeasurePreserving e volume volume := hp.comp b.repr.measurePreserving
  let f := (ContinuousLinearEquiv.refl ℝ X).prodCongr e.symm
  have hs : Prod.fst '' O = Prod.fst '' (f ⁻¹' O) := by
    ext x
    constructor
    · rintro ⟨⟨x,y⟩,hy,rfl⟩
      exact ⟨(x,e y),show (x,e.symm (e y)) ∈ O by rwa [e.symm_apply_apply],rfl⟩
    · rintro ⟨⟨x,y⟩,hy,rfl⟩
      exact ⟨(x,e.symm y),hy,rfl⟩
  have hg : (fun x => ∫ y, g (x,y)) = fun x => ∫ y, (g ∘ f) (x,y) := by
    funext x
    have hi := he.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z => g (x,e.symm z))
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hi
    exact hi
  rw [hs,hg]
  exact (h.reindex f).pi_marginal

theorem prekopa (h : Weight O g) {x y : X} (hx : x ∈ Prod.fst '' O) (hy : y ∈ Prod.fst '' O)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (v : E) :
    GeometricMean.mean p (fun z => ⟪(∫ t, g (x,t)) z,z⟫)
      (fun z => ⟪(∫ t, g (y,t)) z,z⟫) v ≤
      ⟪(∫ t, g ((1-p) • x + p • y,t)) v,v⟫ :=
  h.marginal.comparison hx hy hp v

end Dar.Prekopa.Weight
