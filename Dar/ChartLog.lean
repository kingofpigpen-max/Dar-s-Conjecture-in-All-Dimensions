module

public import Dar.ChartDensity
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Log concavity on almost every parameter domain

The comparison for each fixed triple is sufficient. A countable
dense set of triples controls the whole open domain by continuity.
-/

open Set MeasureTheory Filter Topology TopologicalSpace

namespace Dar.Boundary.Chart

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SecondCountableTopology Y] {η : Measure X} {Γ : X → Set Y} {f : X × Y → ℝ}

theorem ae_log_concave (hc : ∀ x, Convex ℝ (Γ x)) (ho : ∀ x, IsOpen (Γ x))
    (hreg : ∀ᵐ x ∂η, ContDiffOn ℝ 2 (fun y => f (x,y)) (Γ x) ∧
      ((∀ y ∈ Γ x, 0 < f (x,y)) ∨ (∀ y ∈ Γ x, f (x,y) = 0)))
    (h : ∀ y z, ∀ a b : ℝ, 0 < a → 0 < b → a+b=1 →
      ∀ᵐ x ∂η, y ∈ Γ x → z ∈ Γ x → 0 < f (x,y) → 0 < f (x,z) →
      a*Real.log (f (x,y))+b*Real.log (f (x,z)) ≤ Real.log (f (x,a • y+b • z))) :
    ∀ᵐ x ∂η, ConcaveOn ℝ (Γ x) (fun y => Real.log (f (x,y))) := by
  let D := range (denseSeq (Y × Y × ℝ))
  let u := fun x (p : Y × Y × ℝ) => p.2.2*Real.log (f (x,p.1)) +
    (1-p.2.2)*Real.log (f (x,p.2.1))
  let w := fun (p : Y × Y × ℝ) => p.2.2 • p.1 + (1-p.2.2) • p.2.1
  let v := fun x (p : Y × Y × ℝ) => Real.log (f (x,w p))
  let S := fun x => Γ x ×ˢ Γ x ×ˢ Ioo (0:ℝ) 1
  have hall : ∀ᵐ x ∂η, ∀ p ∈ D, p ∈ S x → 0 < f (x,p.1) → 0 < f (x,p.2.1) →
      u x p ≤ v x p := by
    apply (ae_ball_iff (countable_range _)).mpr
    intro p _
    by_cases h' : p.2.2 ∈ Ioo (0:ℝ) 1
    · filter_upwards [h p.1 p.2.1 p.2.2 (1-p.2.2) h'.1 (sub_pos.mpr h'.2) (by ring)]
        with x hx hp
      exact hx hp.1 hp.2.1
    exact Eventually.of_forall fun _ hp => (h' hp.2.2).elim
  filter_upwards [hall,hreg] with x hx hr
  refine ⟨hc x,?_⟩
  intro y hy z hz a b ha hb hab
  rcases ha.eq_or_lt with ha|ha
  · subst a
    simp only [zero_add] at hab
    simp [hab]
  rcases hb.eq_or_lt with hb|hb
  · subst b
    simp only [add_zero] at hab
    simp [hab]
  have ht := hc x hy hz ha.le hb.le hab
  rcases hr.2 with hp|hp
  · have hs : (y,z,a) ∈ S x := ⟨hy,hz,ha,by linarith⟩
    have hd : (y,z,a) ∈ closure (S x ∩ D) :=
      ((ho x).prod ((ho x).prod isOpen_Ioo)).inter_closure ⟨hs,denseRange_denseSeq _ _⟩
    have ht' : w (y,z,a) ∈ Γ x := by simp only [w,show 1-a=b by linarith]; exact ht
    have hg : ∀ t ∈ Γ x, ContinuousAt (fun y => Real.log (f (x,y))) t :=
      fun t ht => (hr.1.continuousOn.continuousAt ((ho x).mem_nhds ht)).log (hp t ht).ne'
    have hy' : ContinuousAt (fun p : Y × Y × ℝ => Real.log (f (x,p.1))) (y,z,a) :=
      (hg _ hy).comp (x := (y,z,a)) (g := fun t : Y => Real.log (f (x,t))) (f := Prod.fst) continuousAt_fst
    have hz' : ContinuousAt (fun p : Y × Y × ℝ => Real.log (f (x,p.2.1))) (y,z,a) :=
      (hg _ hz).comp (x := (y,z,a)) (g := fun t : Y => Real.log (f (x,t))) (f := fun p : Y × Y × ℝ => p.2.1) continuousAt_snd.fst
    have hd' : ContinuousAt (fun p : Y × Y × ℝ => p.2.2) (y,z,a) := continuousAt_snd.snd
    have hu : ContinuousAt (u x) (y,z,a) := by
      unfold u
      exact (hd'.mul hy').add (((continuousAt_const (y := (1:ℝ))).sub hd').mul hz')
    have hw : Continuous w := by unfold w; fun_prop
    have hv : ContinuousAt (v x) (y,z,a) := (hg _ ht').comp hw.continuousAt
    have he := ContinuousWithinAt.closure_le hd hu.continuousWithinAt hv.continuousWithinAt
      fun p h' => hx p h'.2 h'.1 (hp _ h'.1.1) (hp _ h'.1.2.1)
    simpa only [u,v,w,show 1-a=b by linarith,smul_eq_mul] using he
  · simp [hp y hy,hp z hz,hp _ ht]

end Dar.Boundary.Chart
