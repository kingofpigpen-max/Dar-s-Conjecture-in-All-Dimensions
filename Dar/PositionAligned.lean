module

public import Dar.PositionEstimate
public import Dar.PositionCancel

@[expose] public section

/-!
# The limiting intersection stays in place

The first contact measure forces the displacement to be vertical.
Testing in the direction of that displacement leaves its squared
length multiplied by a strictly positive contact mass.
-/

open MeasureTheory Set ConvexBody Metric Filter Topology
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Dar
open Competitor Cut Schwarz

namespace Configuration
open Boundary Perturbed

variable {j r : ℕ} {w : ℝ} (A : Configuration w j r)

private theorem vertical_displacement {a : E (j+1)}
    (h : ∀ᵐ u ∂A.μ, ⟪a,u.val⟫ = 0) : a ∈ A.vertical := by
  rw [← A.vertical.orthogonal_orthogonal,Submodule.mem_orthogonal']
  change ∀ x ∈ A.S, ⟪a,x⟫ = 0
  have he : A.S ≤ LinearMap.ker (innerₗ (E (j+1)) a) := by
    unfold S
    rw [← A.span,Submodule.span_le]
    rintro _ ⟨u,hu,rfl⟩
    exact Measure.support_subset_of_isClosed (isClosed_eq
      (show Continuous (fun u : U (j+1) => ⟪a,u.val⟫) by fun_prop) continuous_const) h hu
  exact fun _ hx => he hx

theorem aligned (ha : A.Affine)
    {e : ℕ → ℝ} (P : ∀ i, RegularPair w (e i) A.K A.L) (he : Tendsto e atTop (𝓝 0))
    (x : ℕ → E (j+1)) {a z : E (j+1)}
    (hx : Tendsto (fun i => x i +ᵥ (P i).K) atTop (𝓝 A.K))
    (hy : Tendsto (fun i => x i +ᵥ (P i).L) atTop (𝓝 (z +ᵥ A.L)))
    (hz : Tendsto (fun i => x i +ᵥ (P i).C) atTop (𝓝 (a +ᵥ A.C)))
    (hμ : ∀ᵐ u ∂A.μ, ⟪a,u.val⟫ = 0)
    (hd : ∀ y ∈ A.C, y+(a-z) ∈ A.L) : a = 0 := by
  have hn := Nat.le_succ_of_le A.dim
  have hv := A.vertical_displacement hμ
  have hr : A.S.reflection a = -a :=
    Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg hv
  have h₁ : ⟪a,z⟫ = ⟪a,a⟫ := by
    have ht := A.S.reflection.inner_map_map a (a-z)
    rw [A.reflected_displacement ha hd,hr,inner_neg_left,inner_sub_right] at ht
    linarith
  have hi := A.contacts.inside
  rw [A.selected.position.inter,interior_inter] at hi
  obtain ⟨M,hm⟩ := moment_bound_limit hn A.lower hi.1 hi.2 A.contacts.inside P he x hx hy hz a
  obtain ⟨hk,hl,hc⟩ := A.reflection_mem ha
  have hs : ∀ y ∈ A.K + A.L, A.S.reflection y ∈ A.K + A.L := by
    intro y hy'
    rw [← SetLike.mem_coe,coe_add] at hy' ⊢
    obtain ⟨k,hk',l,hl',rfl⟩ := hy'
    exact ⟨_,hk k hk',_,hl l hl',(map_add _ _ _).symm⟩
  rw [moment_vadd,moment_vadd,moment_vadd,h₁,
    moment_reflected hn ⟨0,add_inside hi.1 hi.2⟩ hs hr,
    moment_reflected hn ⟨0,A.contacts.inside⟩ hc hr,
    moment_reflected hn ⟨0,hi.1⟩ hk hr,
    moment_reflected hn ⟨0,hi.2⟩ hl hr] at hm
  obtain ⟨hnz,_⟩ := A.selected.position.contacts_nonzero (Nat.succ_pos j) model
    A.lower A.upper A.selected.minimum A.drop A.contacts A.contacts.symm
  have heq := position_cancel hn A.lower A.upper A.selected.position A.selected.minimum
    A.contacts hnz ⟪a,a⟫ ⟨M,hm⟩
  exact inner_self_eq_zero.mp (le_antisymm heq real_inner_self_nonneg)

theorem aligned_subseq (ha : A.Affine)
    {e : ℕ → ℝ} (P : ∀ i, RegularPair w (e i) A.K A.L)
    (hp : ∀ i, 0 < e i) (he : Tendsto e atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → E (j+1)) (z : E (j+1)), StrictMono φ ∧
      z ∈ maxSet A.K A.L ∧
      Tendsto (fun i => x i +ᵥ (P (φ i)).K) atTop (𝓝 A.K) ∧
      Tendsto (fun i => x i +ᵥ (P (φ i)).L) atTop (𝓝 (z +ᵥ A.L)) ∧
      Tendsto (fun i => x i +ᵥ (P (φ i)).C) atTop (𝓝 A.C) := by
  have hn := Nat.le_succ_of_le A.dim
  have h₀ := A.selected.position.perturbed_min hn A.lower A.upper A.selected.minimum
  obtain ⟨φ,x,z,D,hφ,hz,hD,hk,hl,hc⟩ :=
    common_inter_subseq hn A.lower A.upper h₀ hp he (fun i => (P i).minimum)
      (fun i => (P i).inter)
  obtain ⟨a,ha',hμ,_⟩ := max_translate hn A.contacts hz
  have hd : D = a +ᵥ A.C := by apply ConvexBody.ext; rw [coe_vadd,hD,ha']
  rw [hd] at hc
  have h₁ : ∀ y ∈ A.C, y+(a-z) ∈ A.L := by
    intro y hy
    obtain ⟨l,hl',he'⟩ := (ha'.subset (mem_vadd_set.mpr ⟨y,hy,rfl⟩)).2
    have hzl : z+l = a+y := he'
    rw [show y+(a-z) = l by rw [← add_sub_assoc,add_comm y a,← hzl]; abel]
    exact hl'
  have hzero := A.aligned ha (e := e ∘ φ) (fun i => P (φ i)) (he.comp hφ.tendsto_atTop)
    x hk hl hc hμ h₁
  rw [hzero,zero_vadd] at hc
  exact ⟨φ,x,z,hφ,hz,hk,hl,hc⟩

end Configuration
end Dar
