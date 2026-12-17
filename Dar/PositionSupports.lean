module

public import Dar.PositionAligned
public import Dar.NoConfiguration

@[expose] public section

/-!
# Regular levels in a common position

The translations aligning the first summands also align the intersections.
Consequently every fixed interior origin works eventually. The index from
which it works may depend on the origin, whereas the energy factor does not.
-/

open MeasureTheory Set ConvexBody Metric Filter Topology
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Dar
open Competitor Cut Schwarz Vanishing

namespace Boundary.RegularPair
variable {n : ℕ} [NeZero n] {w ε : ℝ} {K₀ L₀ : ConvexBody (E n)}
  (P : RegularPair w ε K₀ L₀)

def level (o : E n) (γ : ℝ) : Set (U n) :=
  {u | (1 + γ) * h (-o +ᵥ P.C) u < h (-o +ᵥ P.K) u}

/-- The comparison on one regularized pair, in the middle degrees only. -/
def Comparison (b : ℝ) : Prop :=
  ∀ o : E n, o ∈ interior (P.C : Set (E n)) →
  ∀ k, 1 ≤ k → k ≤ n - 3 → ∀ γ, 0 < γ → γ < cutoff (n - 1) b →
    ∃ F : Energies ((singular (U n)).group k (P.level o γ)),
      F.Estimates (1 + γ) b (n - 1 - k) ∧
      (singular _).TestsNear k (P.level o γ) F

end Boundary.RegularPair

namespace Configuration
open Boundary Perturbed

variable {j r : ℕ} {w : ℝ} (A : Configuration w j r)

/-- A single factor for all sufficiently small perturbations. -/
def UniformComparison : Prop :=
  ∃ b δ : ℝ, 1 < b ∧ 0 < δ ∧ ∀ ε ∈ Ioo (0 : ℝ) δ,
    ∀ P : RegularPair w ε A.K A.L, P.Comparison b

private theorem centered_limit {X : ConvexBody (E (j+1))}
    {Y : ℕ → ConvexBody (E (j+1))} {x : ℕ → E (j+1)}
    (hy : Tendsto (fun i => x i +ᵥ Y i) atTop (𝓝 X)) (a : E (j+1)) :
    Tendsto (fun i => -(a - x i) +ᵥ Y i) atTop (𝓝 (-a +ᵥ X)) := by
  convert WidthFrame.translate_tendsto hy (-a) using 1
  funext i
  rw [vadd_vadd]
  congr 1
  abel

theorem estimates_of_comparison (ha : A.Affine) (hcomp : A.UniformComparison) :
    A.Estimates := by
  obtain ⟨b,δ,hb,hδ,H⟩ := hcomp
  let e : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hp : ∀ i, 0 < e i := by intro i; unfold e; positivity
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn := Nat.le_succ_of_le A.dim
  have h₀ := A.selected.position.perturbed_min hn A.lower A.upper A.selected.minimum
  let P (i : ℕ) : RegularPair w (e i) A.K A.L :=
    Classical.choice (regular_exists hn A.lower A.upper h₀.toNormalized (hp i))
  obtain ⟨φ,x,z,hφ,_,hK,_,hC⟩ := A.aligned_subseq ha P hp he
  refine ⟨b,hb,?_⟩
  intro a hai
  let o (i : ℕ) := a.val - x i
  have hk := centered_limit (Y := fun i => (P (φ i)).K) hK a.val
  have hc := centered_limit (Y := fun i => (P (φ i)).C) hC a.val
  let S : Supports (U (j+1)) :=
    ⟨h (-a.val +ᵥ A.K),h (-a.val +ᵥ A.C),
      fun i => h (-(o i) +ᵥ (P (φ i)).K),fun i => h (-(o i) +ᵥ (P (φ i)).C),
      Convex.continuous_innerSupportFun_sphere _,Convex.continuous_innerSupportFun_sphere _,
      fun u => (innerSupportFun_pos_iff (origin_inside hai)).mpr (ne_zero_of_mem_unit_sphere u),
      Convex.tendstoUniformly_innerSupportFun_of_tendsto hk,
      Convex.tendstoUniformly_innerSupportFun_of_tendsto hc⟩
  obtain ⟨s,hs,hs'⟩ := eventual_inball hc (origin_inside hai)
  have good : ∀ᶠ i in atTop, (P (φ i)).Comparison b ∧
      o i ∈ interior ((P (φ i)).C : Set (E (j+1))) := by
    filter_upwards [hs',(he.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hδ)] with i hi hi'
    refine ⟨H _ ⟨hp _,hi'⟩ _,?_⟩
    have hi0 : 0 ∈ interior ((-(o i) +ᵥ (P (φ i)).C) : Set (E (j+1))) :=
      mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ hs) hi)
    rw [coe_vadd,interior_vadd] at hi0
    obtain ⟨y,hy,heq⟩ := mem_vadd_set.mp hi0
    rwa [show o i = y by exact neg_add_eq_zero.mp heq]
  have chooseEnergy (k : ℕ) (γ : ℝ) (i : ℕ) :
      ∃ F : Energies ((singular _).group k (S.regular i γ)),
      (P (φ i)).Comparison b → o i ∈ interior ((P (φ i)).C : Set (E (j+1))) →
      1 ≤ k → k ≤ j+1-3 → 0 < γ → γ < cutoff (j+1-1) b →
      F.Estimates (1+γ) b (j+1-1-k) ∧ (singular _).TestsNear k (S.regular i γ) F := by
    by_cases hgood : (P (φ i)).Comparison b ∧
        o i ∈ interior ((P (φ i)).C : Set (E (j+1))) ∧
        1 ≤ k ∧ k ≤ j+1-3 ∧ 0 < γ ∧ γ < cutoff (j+1-1) b
    · obtain ⟨hco,ho,hk,hk',hg,hg'⟩ := hgood
      obtain ⟨F,hF⟩ := hco _ ho k hk hk' γ hg hg'
      exact ⟨F,fun _ _ _ _ _ _ => hF⟩
    · exact ⟨⟨fun _ => ∅,fun _ => ∅⟩,fun hco ho hk hk' hg hg' =>
        (hgood ⟨hco,ho,hk,hk',hg,hg'⟩).elim⟩
  choose F hF using chooseEnergy
  refine ⟨S,rfl,rfl,⟨⟨F,?_,?_⟩⟩⟩
  · intro k hk hk' γ hg hg'
    filter_upwards [good] with i hi
    exact (hF k γ i hi.1 hi.2 hk hk' hg hg').1
  · intro k hk hk' γ hg hg'
    filter_upwards [good] with i hi
    exact (hF k γ i hi.1 hi.2 hk hk' hg hg').2

end Configuration
end Dar
