module

public import Dar.PrekopaSlice

@[expose] public section

/-!
# Regular weights and their projections

A regular weight has continuous directional derivatives through
order two on the whole space. Its two-jet vanishes off a bounded
open convex set and satisfies the block condition inside the set.
These requirements are stable under one-dimensional projection.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace Dar.Prekopa

variable {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Regular (O : Set X) (g : X → Operator E) (D : X → First X E) (H : X → Second X E) :
    Prop where
  isOpen : IsOpen O
  convex : Convex ℝ O
  compact : IsCompact (closure O)
  cont : Continuous g
  first : ∀ d, Continuous (fun x => D x d)
  second : ∀ d e, Continuous (fun x => H x d e)
  diff : ∀ x d (s : ℝ), HasDerivAt (fun t => g (x + t • d)) (D (x + s • d) d) s
  diff2 : ∀ x d e (s : ℝ), HasDerivAt (fun t => D (x + t • d) e) (H (x + s • d) d e) s
  nakano : ∀ x ∈ O, Nakano (g x) (D x) (H x)
  zero : ∀ x, x ∉ O → g x = 0 ∧ D x = 0 ∧ H x = 0

def Weight (O : Set X) (g : X → Operator E) : Prop := ∃ D H, Regular O g D H

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem Nakano.restrict {A : Operator E} {D : First X E} {H : Second X E}
    (h : Nakano A D H) (f : Y → X) :
    Nakano A (fun d => D (f d)) (fun d e => H (f d) (f e)) :=
  ⟨h.positive,h.definite,fun _ => h.symm _,fun _ _ => h.flip _ _,
    fun m d => h.bound m (f ∘ d)⟩

variable {O : Set (X × ℝ)} {g : X × ℝ → Operator E} {D : X × ℝ → First (X × ℝ) E}
  {H : X × ℝ → Second (X × ℝ) E} [FiniteDimensional ℝ E]

theorem Regular.slice_nakano (h : Regular O g D H) {x : X} (hx : x ∈ Prod.fst '' O) :
    Nakano (slice g x) (fun d => ∫ t, D (x,t) (d,0)) (fun d e => ∫ t, H (x,t) (d,0) (e,0)) := by
  obtain ⟨a,b,hab,he⟩ := slice_interval h.isOpen h.convex h.compact hx
  have hd (t : ℝ) : HasDerivAt (fun s => g (x,s)) (D (x,t) (0,1)) t ∧
      ∀ d, HasDerivAt (fun s => D (x,s) d) (H (x,t) (0,1) d) t := by
    constructor
    · simpa using h.diff (x,0) (0,1) t
    · intro d
      simpa using h.diff2 (x,0) (0,1) d t
  have hm := nakano_integral (g := fun t => g (x,t)) (D := fun t => D (x,t))
    (H := fun t => H (x,t)) hab (0,1)
    (h.cont.comp (continuous_const.prodMk continuous_id))
    (fun d => (h.first d).comp (continuous_const.prodMk continuous_id))
    (fun d e => (h.second d e).comp (continuous_const.prodMk continuous_id))
    (fun t ht => h.nakano _ ((he t).mpr ht)) (fun t _ => hd t)
    (fun t ht => h.zero _ (mt (he t).mp ht))
  exact hm.restrict (fun d : X => (d,0))

theorem Weight.slice [FiniteDimensional ℝ X] (h : Weight O g) :
    Weight (Prod.fst '' O) (Prekopa.slice g) := by
  obtain ⟨D,H,h⟩ := h
  let d : X → X × ℝ := fun v => (v,0)
  have hz (p) (hpo : p ∉ O) := (h.zero p hpo).1
  have hdz (v) (p) (hpo : p ∉ O) : D p (d v) = 0 := by rw [(h.zero p hpo).2.1]; rfl
  have hhz (v w) (p) (hpo : p ∉ O) : H p (d v) (d w) = 0 := by rw [(h.zero p hpo).2.2]; rfl
  refine ⟨fun x v => Prekopa.slice (fun p => D p (d v)) x,
    fun x v w => Prekopa.slice (fun p => H p (d v) (d w)) x,
    isOpenMap_fst _ h.isOpen,?_,?_,slice_continuous h.compact h.cont hz,
    fun v => slice_continuous h.compact (h.first _) (hdz v),
    fun v w => slice_continuous h.compact (h.second _ _) (hhz v w),?_,?_,
    fun _ hx => h.slice_nakano hx,?_⟩
  · exact h.convex.linear_image (LinearMap.fst ℝ X ℝ)
  · exact (h.compact.image continuous_fst).of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono subset_closure) (h.compact.image continuous_fst).isClosed)
  · intro x v s
    refine slice_deriv h.compact h.cont (h.first _) hz (hdz v) x v s ?_
    intro t r
    simpa [d] using h.diff (x,t) (d v) r
  · intro x v w s
    refine slice_deriv h.compact (h.first _) (h.second _ _) (hdz w) (hhz v w) x v s ?_
    intro t r
    simpa [d] using h.diff2 (x,t) (d v) (d w) r
  · intro x hx
    exact ⟨slice_zero hz hx,funext (fun v => slice_zero (hdz v) hx),
      funext (fun v => funext (fun w => slice_zero (hhz v w) hx))⟩

end Dar.Prekopa
