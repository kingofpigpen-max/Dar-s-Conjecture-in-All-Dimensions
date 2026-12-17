module

public import Dar.FormDifferentiation

@[expose] public section

/-!
# Local uniform comparison of the quadratic energies

For an arbitrary factor greater than one, the same comparison holds
for every alternating form when the parameters are sufficiently
close. Compactness is used only on the unit sphere in the
finite-dimensional space of alternating forms.
-/

open TauCeti Module Metric Bundle Filter Set MeasureTheory
open NormedSpace (normalize norm_smul_normalize norm_normalize)
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)

theorem pair_positive {B : V → ℝ} {x : V} (hB : ContDiffAt ℝ 2 B x)
    (hp : ∀ v : V, v ≠ 0 → 0 < ⟪hessian B x v,v⟫)
    {φ : Form V k} (hφ : φ ≠ 0) : 0 < weightedPair b (hessian B x) φ φ := by
  have hm : ∀ v : V, v ≠ 0 → 0 < metric (fun _ => 1) B x v v := by
    intro v hv
    rw [← tensor_inner]
    exact hp v hv
  obtain ⟨A,hg⟩ := exists_normalized hB hm
  have he : φ.compContinuousLinearMap A ≠ 0 := by
    intro h
    apply hφ
    ext v
    have hz := DFunLike.congr_fun h (A.inverse ∘ v)
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hz
    have hv : A ∘ A.inverse ∘ v = v := funext fun i =>
      (normalized_invertible hg).self_apply_inverse (v i)
    rw [hv] at hz
    exact hz
  rw [hessian,weightedPair_frame b hg,normalized_iff.mp hg,weightedPair_id]
  exact mul_pos (normalized_det_pos b hg)
    ((alternatingFormInner_self_nonneg _).lt_of_ne (Ne.symm (mt alternatingFormInner_self_eq_zero.mp he)))

theorem pair_scale (M : V →L[ℝ] V) (φ : Form V k) (c : ℝ) :
    weightedPair b M (c • φ) (c • φ) = c^2 * weightedPair b M φ φ := by
  have he : (c • φ).compContinuousLinearMap M.inverse = c • φ.compContinuousLinearMap M.inverse := by
    ext; rfl
  rw [weightedPair,weightedPair,he,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem local_comparison {B : ℝ → V → ℝ} {p c : ℝ} {x : V}
    (hc : 1 < c) (hB : ContDiffAt ℝ 3 (Function.uncurry B) (p,x))
    (h : ContDiffAt ℝ 2 (B p) x) (hp : ∀ v : V, v ≠ 0 → 0 < ⟪hessian (B p) x v,v⟫) :
    ∀ᶠ q : ℝ × V in 𝓝 (p,x), ∀ φ : Form V k,
      weightedPair b (hessian (B p) q.2) φ φ ≤ c * weightedPair b (hessian (B q.1) q.2) φ φ := by
  let G (q : (ℝ × V) × Form V k) := weightedPair b (hessian (B q.1.1) q.1.2) q.2 q.2
  have hG (φ : Form V k) : ContinuousAt G ((p,x),φ) := by
    have hm : ContDiffAt ℝ 1 (fun q : (ℝ × V) × Form V k => hessian (B q.1.1) q.1.2)
        ((p,x),φ) :=
      (hessian_family (B := B) (p := (p,x)) hB).comp (f := Prod.fst)
        (g := fun q : ℝ × V => hessian (B q.1) q.2) ((p,x),φ) contDiffAt_fst
    exact (pair_family b hm (hessian_invertible hp) contDiffAt_snd).continuousAt
  have hu : ∀ᶠ q : ℝ × V in 𝓝 (p,x), ∀ φ ∈ sphere (0 : Form V k) 1,
      G ((p,q.2),φ) < c * G (q,φ) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro φ hφ
    have hφ' : φ ≠ 0 := by
      intro he
      rw [he,mem_sphere_zero_iff_norm,norm_zero] at hφ
      exact zero_ne_one hφ
    have ht : ContinuousAt (fun q : (ℝ × V) × Form V k => G ((p,q.1.2),q.2)) ((p,x),φ) :=
      (hG φ).comp (f := fun q : (ℝ × V) × Form V k => ((p,q.1.2),q.2))
        (x := ((p,x),φ)) (by fun_prop)
    exact ht.eventually_lt (continuousAt_const.mul (hG φ))
      (lt_mul_of_one_lt_left (pair_positive b h hp hφ') hc)
  filter_upwards [hu] with q hq
  intro φ
  by_cases hφ : φ = 0
  · simp [hφ,weightedPair]
  have hn := hq (normalize φ) (mem_sphere_zero_iff_norm.mpr (norm_normalize hφ))
  have hw := mul_le_mul_of_nonneg_left hn.le (sq_nonneg ‖φ‖)
  unfold G at hw
  rw [← pair_scale,mul_left_comm _ c,← pair_scale,norm_smul_normalize] at hw
  exact hw

end

end Dar.Forms.Projective
