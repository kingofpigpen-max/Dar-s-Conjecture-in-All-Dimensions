module

public import Dar.CapCluster

@[expose] public section

/-!
# Separation by a limiting direction

The estimates are uniform for a ball of choices of origin. We state the
result for the unit vector used in the degree calculation. At a limiting
contact direction the exposed face of the second summand is enlarged
by the full set of maximizing translations.
-/

open MeasureTheory Set Filter Topology ConvexBody Metric
open scoped Pointwise RealInnerProductSpace

namespace Dar.Configuration
open Competitor Cut

variable {j r : ℕ} {w ρ γ : ℝ} (F : Configuration w j r)

noncomputable def enlarged := F.L + maxBody (Nat.le_succ_of_le F.dim) F.selected.position F.contacts

theorem sub_enlarged : (F.C : Set (E (j+1))) ⊆ F.enlarged := by
  rw [F.selected.position.inter,enlarged,coe_add]
  exact fun x hx => ⟨x,hx.2,0,zero_mem_maxSet F.selected.position,add_zero _⟩

def second (u : U (j+1)) : Set (E (j+1)) :=
  {y | y ∈ exposed F.C u ∨ (h F.enlarged u = h F.C u ∧ y ∈ exposed F.enlarged u)}

def Separated (u : U (j+1)) (ω a : E (j+1)) (γ ρ : ℝ) : Prop :=
  ∃ x ∈ exposed F.K u, ∃ y ∈ F.second u, γ*ρ ≤ ⟪ω,x-y-γ • (y-a)⟫

variable {u : sphere (0 : F.S) 1} {a ω : E (j+1)} {v : ℕ → sphere (0 : F.S) 1}
  {p : ℕ → Ioo (0 : ℝ) 1} {D : ℝ}

theorem second_of_contact {y z : E (j+1)}
    (hν : u.val.val ∈ Submodule.span ℝ (Subtype.val '' F.ν.support))
    (he : h F.L (capDirection u) = h F.C (capDirection u))
    (hy : y ∈ exposed F.L (capDirection u)) (hz : z ∈ maxSet F.K F.L) :
    y+z ∈ F.second (capDirection u) := by
  have hμ : (capDirection u).val ∈ Submodule.span ℝ (Subtype.val '' F.μ.support) :=
    F.span.ge u.val.property
  have hn := Nat.le_succ_of_le F.dim
  have hB : h F.enlarged (capDirection u) = h F.L (capDirection u) :=
    h_add_maxBody hn F.selected.position F.contacts hμ hν
  refine Or.inr ⟨hB.trans he,?_,?_⟩
  · rw [← SetLike.mem_coe,enlarged,coe_add]
    exact ⟨y,hy.1,z,hz,rfl⟩
  rw [inner_add_left,hy.2,maxSet_orthogonal hn F.selected.position F.contacts hz hμ hν,
    add_zero,hB]

private theorem choose_second {x y c : E (j+1)} (hx : x ∈ exposed F.K (capDirection u))
    (hc : c ∈ exposed F.C (capDirection u)) (hy : y ∈ F.second (capDirection u))
    (hγ : 0 < γ) (hh : γ*ρ ≤ ⟪ω,x-y-γ • (c-a)⟫) :
    F.Separated (capDirection u) ω a γ ρ := by
  refine ⟨x,hx,?_⟩
  simp only [inner_sub_right, real_inner_smul_right] at hh
  rcases le_total ⟪ω,c⟫ ⟪ω,y⟫ with h | h
  · refine ⟨c,Or.inl hc,?_⟩
    simp only [inner_sub_right, real_inner_smul_right]
    linarith
  refine ⟨y,hy,?_⟩
  simp only [inner_sub_right, real_inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left h hγ.le]

private theorem bounded_case
    (hu : Tendsto v atTop (𝓝 u)) (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0))
    (hw : Tendsto (fun i => (F.G (p i) (v i)).val.val) atTop (𝓝 ω))
    (A : ∀ i, CutPiece F.selected.position (capDirection (v i)) (p i))
    (B : ∀ i, CutPiece F.selected.position (-(capDirection (v i))) (other (p i)))
    (hq : ∀ᶠ i in atTop, mass F.μ (A i) ≤ D*(p i).val)
    {c : E (j+1)} {d : ℕ → E (j+1)} (hc : c ∈ exposed F.C (capDirection u))
    (hd : Tendsto d atTop (𝓝 c)) (hr : 0 < ρ) (hγ : 0 < γ)
    (he : ∀ i, ∃ x ∈ (A i).X, ∃ y ∈ (A i).Y,
      ⟪F.dir (capDirection (v i)) (p i),x-y-(B i).z-γ • (d i-a)⟫ ≤ -(γ*ρ)) :
    F.Separated (capDirection u) ω a γ ρ := by
  have hv := (continuous_capDirection.tendsto _).comp hu
  obtain ⟨hν,hL⟩ := direction_of_mass (Nat.le_succ_of_le F.dim) F.contacts A hv hp hq
  choose x hx y hy ht using he
  obtain ⟨X,Y,z,φ,hX,hY,hφ,hx',hy',hz,hz'⟩ := cluster_pieces hv hp A B hx hy
  apply F.choose_second hX hc (F.second_of_contact hν hL hY hz) hγ
  rw [sub_add_eq_sub_sub]
  apply ge_of_tendsto ((hw.comp hφ.tendsto_atTop).inner
    (((hx'.sub hy').sub hz').sub ((tendsto_const_nhds (x := γ)).smul
      ((hd.comp hφ.tendsto_atTop).sub (tendsto_const_nhds (x := a))))))
  exact Eventually.of_forall fun i => F.G_estimate (u := v (φ i)) (p := p (φ i))
    (mul_pos hγ hr) (ht (φ i))

private theorem split_cases
    (hu : Tendsto v atTop (𝓝 u)) (hp : Tendsto (fun i => (p i).val) atTop (𝓝 0))
    (hw : Tendsto (fun i => (F.G (p i) (v i)).val.val) atTop (𝓝 ω))
    (A : ∀ i, CutPiece F.selected.position (capDirection (v i)) (p i))
    (B : ∀ i, CutPiece F.selected.position (-(capDirection (v i))) (other (p i)))
    {c : E (j+1)} {d : ℕ → E (j+1)} (hc : c ∈ exposed F.C (capDirection u))
    (hd : Tendsto d atTop (𝓝 c))
    (hd' : ∀ i, d i ∈ F.C ∧ ⟪d i,(capDirection (v i)).val⟫ =
      capHeight ⟨0,F.contacts.inside⟩ (capDirection (v i)) (p i))
    (hr : 0 < ρ) (hl : ∀ v, 4*ρ ≤ h F.C v) (ha : ‖a‖ ≤ ρ)
    (hγ : 0 < γ) (hg : γ ≤ 1)
    (he : ∀ᶠ i in atTop, ∃ x ∈ (A i).X, ∃ y ∈ (A i).Y,
      ⟪F.dir (capDirection (v i)) (p i),x-y-(B i).z-γ • (d i-a)⟫ ≤ -(γ*ρ)) :
    F.Separated (capDirection u) ω a γ ρ := by
  let T := ((j+1:ℕ):ℝ)/(γ*ρ)
  by_cases hq : ∀ᶠ i in atTop, mass F.μ (A i) ≤ T*(p i).val
  · obtain ⟨φ,hφ,hh⟩ := extraction_of_eventually_atTop he
    exact F.bounded_case (v := v ∘ φ) (p := p ∘ φ) (hu.comp hφ.tendsto_atTop)
      (hp.comp hφ.tendsto_atTop) (hw.comp hφ.tendsto_atTop) (fun i => A (φ i))
      (fun i => B (φ i)) (hφ.tendsto_atTop.eventually hq) hc (hd.comp hφ.tendsto_atTop) hr hγ hh
  obtain ⟨φ,hφ,hh⟩ := extraction_of_frequently_atTop (not_eventually.mp hq)
  obtain ⟨x,hx,hx'⟩ := F.K.exists_mem_inner_eq_innerSupportFun (capDirection u).val
  refine ⟨x,⟨hx,hx'⟩,c,Or.inl hc,?_⟩
  have ht := hd.comp hφ.tendsto_atTop
  apply ge_of_tendsto ((hw.comp hφ.tendsto_atTop).inner
    (((tendsto_const_nhds (x := x)).sub ht).sub ((tendsto_const_nhds (x := γ)).smul
      (ht.sub (tendsto_const_nhds (x := a))))))
  refine Eventually.of_forall fun i => F.G_estimate (u := v (φ i)) (p := p (φ i))
    (mul_pos hγ hr) ?_
  exact F.large_mass (A (φ i)) (v (φ i)).val.property hr hl ha (hd' (φ i)).1 (hd' (φ i)).2
    hγ hg (le_of_not_ge (hh i)) x hx

/-- Lemma A.2 in the normalization of the sphere map. The fixed margin
also excludes vanishing of the limiting mass-normalized moment. -/
theorem limiting_direction :
    ∃ ρ g : ℝ, 0 < ρ ∧ 0 < g ∧ ∀ γ : ℝ, 0 < γ → γ ≤ g →
      ∀ a : E (j+1), ‖a‖ ≤ ρ →
      ∀ (v : ℕ → sphere (0 : F.S) 1) (p : ℕ → Ioo (0 : ℝ) 1)
        (u : sphere (0 : F.S) 1) (ω : E (j+1)), Tendsto v atTop (𝓝 u) →
        Tendsto (fun i => (p i).val) atTop (𝓝 0) →
        Tendsto (fun i => (F.G (p i) (v i)).val.val) atTop (𝓝 ω) →
        F.Separated (capDirection u) ω a γ ρ := by
  obtain ⟨ρ,hr,hl⟩ := F.support_min
  obtain ⟨b,g,hb,hg,hs⟩ := F.shift_estimate hr hl
  refine ⟨ρ,min g 1,hr,lt_min hg zero_lt_one,?_⟩
  intro γ hγ hγ' a ha v p u ω hu hp hw
  obtain ⟨c,d,φ,hc,hφ,hd,he⟩ := cluster_section (X := F.C) ⟨0,F.contacts.inside⟩
    ((continuous_capDirection.tendsto _).comp hu) hp
  let A (i : ℕ) := cutPiece F.selected.position (capDirection (v (φ i))) (p (φ i))
  let B (i : ℕ) := cutPiece F.selected.position (-(capDirection (v (φ i)))) (other (p (φ i)))
  apply F.split_cases (v := v ∘ φ) (p := p ∘ φ) (hu.comp hφ.tendsto_atTop)
    (hp.comp hφ.tendsto_atTop) (hw.comp hφ.tendsto_atTop) A B hc hd he hr hl ha hγ
    (hγ'.trans (min_le_right _ _))
  filter_upwards [(hp.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hb)] with i hi
  exact hs _ _ (v (φ i)).val.property (le_of_lt hi) γ hγ (hγ'.trans (min_le_left _ _))
    a ha _ (he i).1 (he i).2 (A i) (B i)

end Dar.Configuration
