module

public import Dar.FormMonotonicity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Uniform comparison of the first derivatives

The comparison error is relative to the energy at the fixed
parameter, uniformly over every alternating form at every point
of a sufficiently small chart. It follows by compactness on the
unit sphere in the space of forms.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory
open NormedSpace (normalize norm_smul_normalize norm_normalize)
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {B : ℝ → V → ℝ} {x : V} {p : ℝ}

def quadratic (B : ℝ → V → ℝ) (x : V) (φ : Form V k) (s : ℝ) : ℝ :=
  weightedPair b (hessian (B s) x) φ φ

theorem quadratic_regular (hB : ContDiffAt ℝ 3 (Function.uncurry B) (p,x))
    (hp : ∀ v : V, v ≠ 0 → 0 < ⟪hessian (B p) x v,v⟫) (φ : Form V k) :
    CurveRegularAt (fun z : V × Form V k => quadratic b B z.1 z.2) (p,(x,φ)) := by
  let G := fun q : ℝ × (V × Form V k) => quadratic b B q.2.1 q.2.2 q.1
  refine curveRegularAt_of_chart (G := G) (σ := id) continuousAt_id ?_
    (Eventually.of_forall fun _ _ => rfl)
  let proj := fun q : ℝ × (V × Form V k) => (q.1,q.2.1)
  have hm : ContDiffAt ℝ 1 (fun q : ℝ × (V × Form V k) => hessian (B q.1) q.2.1) (p,(x,φ)) :=
    (hessian_family (B := B) (p := (p,x)) hB).comp (f := proj)
      (g := fun q : ℝ × V => hessian (B q.1) q.2) _ (by unfold proj; fun_prop)
  have hf : ContDiffAt ℝ 1 (fun q : ℝ × (V × Form V k) => q.2.2) (p,(x,φ)) := by fun_prop
  exact pair_family b hm (hessian_invertible hp) hf

theorem quadratic_scale (B : ℝ → V → ℝ) (x : V) (φ : Form V k) (c : ℝ) :
    quadratic b B x (c • φ) = fun t => c^2 * quadratic b B x φ t :=
  funext fun _ => pair_scale b _ φ c

theorem quadratic_deriv_scale (B : ℝ → V → ℝ) (x : V) (φ : Form V k) (c p : ℝ) :
    deriv (quadratic b B x (c • φ)) p = c^2 * deriv (quadratic b B x φ) p := by
  rw [quadratic_scale,deriv_const_mul_field]

theorem local_slope_comparison {ε : ℝ}
    (hε : 0 < ε) (hB : ContDiffAt ℝ 3 (Function.uncurry B) (p,x))
    (h : ContDiffAt ℝ 2 (B p) x) (hp : ∀ v : V, v ≠ 0 → 0 < ⟪hessian (B p) x v,v⟫) :
    ∀ᶠ q : ℝ × V in 𝓝 (p,x), ∀ φ : Form V k,
      deriv (quadratic b B q.2 φ) q.1 ≤
        deriv (quadratic b B q.2 φ) p + ε * quadratic b B q.2 φ p := by
  have hu : ∀ᶠ q : ℝ × V in 𝓝 (p,x), ∀ φ ∈ sphere (0 : Form V k) 1,
      deriv (quadratic b B q.2 φ) q.1 <
        deriv (quadratic b B q.2 φ) p + ε * quadratic b B q.2 φ p := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro φ hφ
    have hφ' : φ ≠ 0 := by
      intro he
      rw [he,mem_sphere_zero_iff_norm,norm_zero] at hφ
      exact zero_ne_one hφ
    have hr := quadratic_regular b hB hp φ
    let r := fun z : (ℝ × V) × Form V k => (z.1.1,(z.1.2,z.2))
    let s := fun z : (ℝ × V) × Form V k => (p,(z.1.2,z.2))
    have h₁ := hr.slope.comp (f := r) (x := ((p,x),φ)) (by unfold r; fun_prop)
    have h₂ := hr.slope.comp (f := s) (x := ((p,x),φ)) (by unfold s; fun_prop)
    have h₃ := hr.value.comp (f := s) (x := ((p,x),φ)) (by unfold s; fun_prop)
    exact h₁.eventually_lt (h₂.add (h₃.const_mul ε))
      (lt_add_of_pos_right _ (mul_pos hε (pair_positive b h hp hφ')))
  filter_upwards [hu] with q hq
  intro φ
  by_cases hφ : φ = 0
  · have hz : quadratic b B q.2 (0 : Form V k) = fun _ => (0 : ℝ) := by
      funext; simp [quadratic,weightedPair]
    rw [hφ,hz]
    simp
  have hn := hq (normalize φ) (mem_sphere_zero_iff_norm.mpr (norm_normalize hφ))
  have hw := mul_le_mul_of_nonneg_left hn.le (sq_nonneg ‖φ‖)
  rw [mul_add,mul_left_comm _ ε,← quadratic_deriv_scale,← quadratic_deriv_scale,
    ← congrFun (quadratic_scale b B q.2 (normalize φ) ‖φ‖) p,norm_smul_normalize] at hw
  exact hw

end

end Dar.Forms.Projective
