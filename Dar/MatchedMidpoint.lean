module

public import Dar.MatchedKernel

@[expose] public section

open Set Filter Topology Module

namespace Dar.Transverse

variable {V W ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {L : Filter ι}

/-!
# Midpoint of the inverse horizontal blocks

After the normalized rows agree, the common gradient at a matched
triple determines the value of each inverse. The first points can
approach any point near zero. The two others need not converge.
-/

variable {e : W →L[ℝ] V} {U P Q : V →L[ℝ] W}

/-- The three errors are measured in the same horizontal coordinates. -/
def Matches (L : Filter ι) (U P Q : V →L[ℝ] W) (x : V) : Prop :=
  ∃ a b c : ι → V, ∃ p : ι → W, Tendsto a L (𝓝 x) ∧
    (∀ᶠ i in L, a i = midpoint ℝ (b i) (c i)) ∧
    Tendsto (fun i => p i - U (a i)) L (𝓝 0) ∧
    Tendsto (fun i => p i - P (b i)) L (𝓝 0) ∧
    Tendsto (fun i => p i - Q (c i)) L (𝓝 0)

theorem Matches.at_point [L.NeBot] {x : V} (h : Matches L U P Q x)
    (h₁ : normalizedRow e U = normalizedRow e P)
    (h₂ : normalizedRow e U = normalizedRow e Q) :
    (U.comp e).inverse (U x) =
      (midpoint ℝ (P.comp e).inverse (Q.comp e).inverse) (U x) := by
  obtain ⟨a,b,c,p,ha,hm,h₀,hb,hc⟩ := h
  let R := (U.comp e).inverse
  let S := (P.comp e).inverse
  let T := (Q.comp e).inverse
  let D := midpoint ℝ S T
  have hp : Tendsto p L (𝓝 (U x)) := by
    simpa [Function.comp_def] using h₀.add ((U.continuous.tendsto _).comp ha)
  have ht : Tendsto (fun i => R (U (a i)) +
      (2:ℝ)⁻¹ • (S (p i - P (b i)) + T (p i - Q (c i)))) L (𝓝 (R (U x))) := by
    have hd := ((S.continuous.tendsto _).comp hb).add ((T.continuous.tendsto _).comp hc)
    simpa [Function.comp_def] using ((R.continuous.tendsto _).comp
      ((U.continuous.tendsto _).comp ha)).add (hd.const_smul (2:ℝ)⁻¹)
  refine tendsto_nhds_unique (ht.congr' ?_) ((D.continuous.tendsto _).comp hp)
  filter_upwards [hm] with i hi
  have hP : R (U (b i)) = S (P (b i)) := DFunLike.congr_fun h₁ (b i)
  have hQ : R (U (c i)) = T (Q (c i)) := DFunLike.congr_fun h₂ (c i)
  simp only [hi,D,midpoint_eq_smul_add,invOf_eq_inv,map_smul,map_add,map_sub,
    hP,hQ,Function.comp_apply,smul_apply,add_apply]
  module

theorem matched_midpoint (ι : Type*) (hu : IsUnit (U.comp e))
    (h₁ : normalizedRow e U = normalizedRow e P)
    (h₂ : normalizedRow e U = normalizedRow e Q)
    (hm : ∀ᶠ x in 𝓝 (0 : V), ∃ M : Filter ι, M.NeBot ∧ Matches M U P Q x) :
    (U.comp e).inverse = midpoint ℝ (P.comp e).inverse (Q.comp e).inverse := by
  let F := e.comp (U.comp e).inverse
  have hf : Tendsto F (𝓝 0) (𝓝 0) := by simpa using F.continuous.tendsto 0
  have he : ⇑(U.comp e).inverse =ᶠ[𝓝 (0 : W)]
      ⇑(midpoint ℝ (P.comp e).inverse (Q.comp e).inverse) := by
    filter_upwards [hf.eventually hm] with w hw
    have hw' : U (F w) = w := by
      change ((U.comp e) * (U.comp e).inverse) w = w
      rw [← ContinuousLinearMap.ringInverse_eq_inverse,Ring.mul_inverse_cancel _ hu,
        one_apply_eq_self]
    obtain ⟨M,hM,hm'⟩ := hw
    exact hw' ▸ hm'.at_point h₁ h₂
  simpa only [ContinuousLinearMap.fderiv] using he.fderiv_eq (𝕜 := ℝ)

end Dar.Transverse
