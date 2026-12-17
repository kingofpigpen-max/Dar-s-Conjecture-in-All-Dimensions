module

public import Dar.GibbsInterior
public import Dar.GibbsCone

@[expose] public section

/-!
# The common neighborhood for all sufficiently small parameters
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}
variable {J : Set (U n)} {A D : Opens (U n)} {W : Set (E n)}

theorem hasNeighborhood (n : ℕ) [NeZero n] : HasNeighborhood n := by
  intro K Y s hi hs he A D J _ hJ hj v hv hc
  obtain ⟨B,hB,hB',P,Q,hP,hQ,hJQ,hQP,hP'⟩ := slope_region hJ hj
  let F := potential K
  let G := gradient F
  let W := G ⁻¹' P
  let O := G ⁻¹' interior Q
  have H : Potential F := gauge_potential hi hs he
  have hG : Continuous G := H.lip.choose_spec.continuous
  have hW : IsCompact W := H.compact_preimage (by simp [F,potential]) hP
  have hO : IsOpen O := isOpen_interior.preimage hG
  have hOQ : closure O ⊆ G ⁻¹' Q :=
    closure_minimal (preimage_mono interior_subset) (hQ.isClosed.preimage hG)
  have hOW : closure O ⊆ W :=
    hOQ.trans (preimage_mono (hQP.trans interior_subset))
  have hb (t : ℝ) (ht : t ∈ Icc (1:ℝ) 2) (u : U n) (hu : u ∈ J) :
      t • u.val ∈ interior Q := hJQ ⟨(t,u),⟨ht,hu⟩,rfl⟩
  have ha (y : E n) (hy : y ∈ W) :
      ∃ u ∈ D, ∃ t : ℝ, 0 < t ∧ G y = t • u.val := by
    obtain ⟨u,hu,t,ht,h⟩ := hP' _ hy
    exact ⟨u,hB' hu,t,lt_of_lt_of_le (by norm_num) ht.1,h⟩
  obtain ⟨r,hr,hr',Γ,hΓ,hl,hc'⟩ := slope_lift hi hs he hv hW ha hc
  obtain ⟨ε,hε,hseg⟩ := stable_segments hW hG hΓ.choose_spec.continuous hc'
  obtain ⟨δ,hδ,hd⟩ := hQ.exists_cthickening_subset_open isOpen_interior hQP
  obtain ⟨h₀,hh₀,hh⟩ := H.uniform_near (lt_min hε hδ)
  have hw {y u : E n} (hu : u ∈ Q) (hy : dist (G y) u < min ε δ) : y ∈ W :=
    show G y ∈ P from interior_subset (hd (thickening_subset_cthickening δ Q
      (mem_thickening_iff.mpr ⟨u,hu,lt_of_lt_of_le hy (min_le_right _ _)⟩)))
  have hm (h) (hh' : h ∈ Ioc 0 h₀) (t) (ht : t ∈ Icc (1:ℝ) 2) (z) (hz : z ∈ noiseBall n)
      (u) (hu : u ∈ J) : radiusMap F h (t,z) u.val ∈ W :=
    hw (interior_subset (hb t ht u hu)) ((hh h hh' z hz).1 _)
  refine ⟨⟨Γ,hΓ,r,hr,hl,O,W,B,hO,hW,hB,hB',hOW,?_,1/2,3,by norm_num,by norm_num,
    by norm_num,fun y hy => hP' _ hy,hr',?_,h₀,hh₀,ε,hε,?_,hm,?_⟩⟩
  · intro y t ht u hu h
    change G y = t • u.val at h
    exact show G y ∈ interior Q from h.symm ▸ hb t ht u hu
  · intro y hy
    simpa using hc' y hy 0 1 le_rfl zero_le_one (by norm_num)
  · intro h hh' z hz s hs' y hy
    exact hw (hOQ hy) ((hh h hh' z hz).2 s hs' y)
  · intro h hh' t ht z hz u hu w hw'
    exact hseg _ (hm h hh' t ht z hz u hu) t ht u.val w
      (lt_of_lt_of_le ((hh h hh' z hz).1 _) (min_le_left _ _)) hw'

end
end Dar.Boundary.Smoothing
