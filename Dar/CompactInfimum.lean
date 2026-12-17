module

public import Dar.Vanishing

@[expose] public section

/-!
# Infima on relatively compact subsets

For every compact set use a common space of competitors for the two
integrals. Comparison of the individual integrals gives one inequality
for the infima. For the other inequality one may enlarge the compact
set and allow an arbitrarily small error in the factor. Only after
taking each infimum do we pass to the supremum over compact sets.
-/

open Set Filter Topology
open scoped ENNReal

namespace Dar.Vanishing

noncomputable section

variable {H : Type} [AddCommGroup H] [Module ℝ H] {I W : Type}
  {b β : ℝ} {p : ℕ}

/-- Two costs on the same representatives of each class. -/
structure CompactCosts (H I W : Type) [AddCommGroup H] [Module ℝ H] where
  fields : Module.Dual ℝ H → Set W
  exists_field : ∀ φ, (fields φ).Nonempty
  K : I → W → ℝ≥0∞
  L : I → W → ℝ≥0∞

namespace CompactCosts
variable (P : CompactCosts H I W)

def infimum (E : I → W → ℝ≥0∞) (φ : Module.Dual ℝ H) (i : I) :=
  ⨅ ω : P.fields φ, E i ω.val

def value (E : I → W → ℝ≥0∞) (φ : Module.Dual ℝ H) :=
  ⨆ i, P.infimum E φ i

def energies : Energies H where
  K φ := {P.value P.K φ}
  L φ := {P.value P.L φ}

def LocalBound (β : ℝ) (p : ℕ) : Prop :=
  ∀ φ i, ∀ ε : ℝ, 0 < ε → ∃ j, ∀ ω ∈ P.fields φ,
    P.infimum P.K φ i ≤ ENNReal.ofReal (β^p+ε) * P.L j ω

def PeriodBound : Prop :=
  ∀ φ : Module.Dual ℝ H, ∀ z, ∃ i : I, ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ ω ∈ P.fields φ, ENNReal.ofReal ((φ z)^2) ≤ C * P.K i ω

theorem finite_test {φ : Module.Dual ℝ H} {ω : W} (hω : ω ∈ P.fields φ)
    {C : ℝ≥0∞} (hc : C < ⊤) (h : ∀ i, P.K i ω ≤ C) : P.energies.HasTest φ := by
  refine ⟨_,mem_singleton _,lt_of_le_of_lt (iSup_le fun i => ?_) hc⟩
  exact (iInf_le (fun f : P.fields φ => P.K i f.val) ⟨ω,hω⟩).trans (h i)

variable {P}

theorem transfer (h : ∀ i φ, ∀ ω ∈ P.fields φ, ENNReal.ofReal b * P.L i ω ≤ P.K i ω)
    (φ : Module.Dual ℝ H) : ENNReal.ofReal b * P.value P.L φ ≤ P.value P.K φ := by
  rw [value,ENNReal.mul_iSup]
  apply iSup_le
  intro i
  refine le_trans ?_ (le_iSup (P.infimum P.K φ) i)
  apply le_iInf
  intro ω
  exact (mul_le_mul_of_nonneg_left (iInf_le (fun f : P.fields φ => P.L i f.val) ω)
    zero_le).trans (h i φ ω.val ω.property)

theorem LocalBound.compare (h : P.LocalBound β p) (hb : 0 < β) (φ : Module.Dual ℝ H) :
    P.value P.K φ ≤ ENNReal.ofReal (β ^ p) * P.value P.L φ := by
  apply iSup_le
  intro i
  have ht : Tendsto (fun ε : ℝ => β^p + ε) (𝓝[>] 0) (𝓝 (β^p)) := by
    simpa using (tendsto_const_nhds (x := β^p)).add
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ))))
  apply ge_of_tendsto (ENNReal.Tendsto.mul_const (b := P.value P.L φ) (ENNReal.tendsto_ofReal ht)
    (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hb p)).ne'))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨j,hj⟩ := h φ i ε hε
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_iSup (P.infimum P.L φ) j) zero_le)
  let : Nonempty (P.fields φ) := (P.exists_field φ).coe_sort
  conv_rhs => arg 2; unfold infimum
  rw [ENNReal.mul_iInf (fun h => (ENNReal.ofReal_ne_top h).elim)]
  exact le_iInf fun ω => hj ω.val ω.property

theorem estimates (hper : P.PeriodBound) (h : P.LocalBound β p) (hb : 0 < β)
    (hle : ∀ i φ, ∀ ω ∈ P.fields φ, ENNReal.ofReal b * P.L i ω ≤ P.K i ω) :
    P.energies.Estimates β b p := by
  constructor
  · intro φ z
    obtain ⟨i,C,hC,hc⟩ := hper φ z
    refine ⟨C,hC,?_⟩
    rintro _ (rfl : _ = P.value P.K φ)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_iSup (P.infimum P.K φ) i) zero_le)
    let : Nonempty (P.fields φ) := (P.exists_field φ).coe_sort
    rw [infimum,ENNReal.mul_iInf (fun h => (hC.ne h).elim)]
    exact le_iInf fun ω => hc ω.val ω.property
  · intro φ
    simpa only [energies,sInf_singleton] using h.compare hb φ
  · rintro φ _ (rfl : _ = P.value P.K φ) _
    have h' := transfer hle φ
    exact ⟨_,mem_singleton _,_,_,tendsto_const_nhds,tendsto_const_nhds,
      fun _ => ⟨_,_,tendsto_const_nhds,tendsto_const_nhds,Eventually.of_forall fun _ => h'⟩⟩

end CompactCosts
end
end Dar.Vanishing
