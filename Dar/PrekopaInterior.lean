module

public import Dar.PrekopaProjection
public import Dar.PrekopaPlateau

@[expose] public section

/-!
# Interior weights

The two-jet is specified only inside the ambient open set O. Its
nonzero part lies in the smaller convex open set S. If the closure
of S lies in O, extension by zero is a regular weight.
-/

open Set Filter Topology

namespace Dar.Prekopa

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Interior (O S : Set X) (g : X → Operator E) (D : X → First X E)
    (H : X → Second X E) : Prop where
  isOpen : IsOpen O
  compact : IsCompact (closure O)
  sub : S ⊆ O
  openS : IsOpen S
  convex : Convex ℝ S
  cont : ∀ x ∈ O, ContinuousAt g x
  first : ∀ x ∈ O, ∀ d, ContinuousAt (fun y => D y d) x
  second : ∀ x ∈ O, ∀ d e, ContinuousAt (fun y => H y d e) x
  diff : ∀ x d (s : ℝ), x+s • d ∈ O → HasDerivAt (fun t => g (x + t • d)) (D (x+s • d) d) s
  diff2 : ∀ x d e (s : ℝ), x+s • d ∈ O →
    HasDerivAt (fun t => D (x + t • d) e) (H (x + s • d) d e) s
  nakano : ∀ x ∈ S, Nakano (g x) (D x) (H x)
  zero : ∀ x ∈ O, x ∉ S → g x = 0 ∧ D x = 0 ∧ H x = 0

namespace Interior

variable {O S : Set X} {g : X → Operator E} {D : X → First X E} {H : X → Second X E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F}

omit [NormedSpace ℝ X] [NormedSpace ℝ F] in
private theorem outside (hs : closure S ⊆ O) (hz : ∀ x ∈ O, x ∉ S → f x = 0)
    {x} (hx : x ∉ O) : O.indicator f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (mt (@hs x) hx)] with y hy
  by_cases h : y ∈ O
  · rw [indicator_of_mem h,hz y h (fun hh => hy (subset_closure hh))]
  · rw [indicator_of_notMem h]

omit [NormedSpace ℝ X] [NormedSpace ℝ F] in
private theorem extend_cont (ho : IsOpen O) (hs : closure S ⊆ O)
    (hc : ∀ x ∈ O, ContinuousAt f x) (hz : ∀ x ∈ O, x ∉ S → f x = 0) :
    Continuous (O.indicator f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ O
  · apply (hc x hx).congr
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (indicator_of_mem hy f).symm
  · exact continuousAt_const.congr (outside hs hz hx).symm

open scoped Classical in
private theorem extend_diff (ho : IsOpen O) (hs : closure S ⊆ O)
    (hz : ∀ x ∈ O, x ∉ S → f x = 0) {x d : X} {s : ℝ} {v : F}
    (hd : x+s • d ∈ O → HasDerivAt (fun t : ℝ => f (x+t • d)) v s) :
    HasDerivAt (fun t : ℝ => O.indicator f (x+t • d))
      (if x+s • d ∈ O then v else 0) s := by
  have ht : Tendsto (fun t : ℝ => x+t • d) (𝓝 s) (𝓝 (x+s • d)) :=
    (show Continuous (fun t : ℝ => x+t • d) from by fun_prop).continuousAt.tendsto
  split_ifs with h
  · apply (hd h).congr_of_eventuallyEq
    filter_upwards [ht.eventually (ho.eventually_mem h)] with t ht'
    exact indicator_of_mem ht' _
  · exact (hasDerivAt_const s (0:F)).congr_of_eventuallyEq ((outside hs hz h).comp_tendsto ht)

open scoped Classical in
theorem extend (h : Interior O S g D H) (hs : closure S ⊆ O) : Weight S (O.indicator g) := by
  have hz (x) (hx : x ∈ O) (hx' : x ∉ S) := (h.zero x hx hx').1
  have hD (d x) (hx : x ∈ O) (hx' : x ∉ S) : D x d = 0 := by rw [(h.zero x hx hx').2.1]; rfl
  have hH (d e x) (hx : x ∈ O) (hx' : x ∉ S) : H x d e = 0 := by rw [(h.zero x hx hx').2.2]; rfl
  refine ⟨fun x d => O.indicator (fun y => D y d) x,
    fun x d e => O.indicator (fun y => H y d e) x,
    h.openS,h.convex,h.compact.of_isClosed_subset isClosed_closure (closure_mono h.sub),
    extend_cont h.isOpen hs h.cont hz,
    fun d => extend_cont h.isOpen hs (fun x hx => h.first x hx d) (hD d),
    fun d e => extend_cont h.isOpen hs (fun x hx => h.second x hx d e) (hH d e),?_,?_,?_,?_⟩
  · intro x d s
    simpa only [Set.indicator] using extend_diff h.isOpen hs hz (h.diff x d s)
  · intro x d e s
    simpa only [Set.indicator] using extend_diff h.isOpen hs (hD e) (h.diff2 x d e s)
  · intro x hx
    simpa only [indicator_of_mem (h.sub hx)] using! h.nakano x hx
  · intro x hx
    by_cases hxo : x ∈ O
    · obtain ⟨h₁,h₂,h₃⟩ := h.zero x hxo hx
      simp [hxo,h₁,h₂,h₃]
      exact ⟨rfl,rfl⟩
    · simp [hxo]
      exact ⟨rfl,rfl⟩

end Interior

end Dar.Prekopa
