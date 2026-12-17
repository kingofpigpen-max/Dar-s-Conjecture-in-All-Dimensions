module

public import Dar.SchwarzRadius

@[expose] public section

/-!
# Schwarz symmetrization along a subspace

Each nonempty section is replaced by the closed ball of the same volume
centered on the orthogonal complement. A nonempty null section gives a
singleton, whereas an empty section stays empty. This distinction preserves
the whole projection, including its boundary.
-/

open MeasureTheory Set Metric Module Filter
open scoped Pointwise Topology

namespace Dar.Schwarz

open Competitor

variable {n r : ℕ} {W : Submodule ℝ (E n)} {A B : Set (E n)}

/-- The symmetrized set in the original Euclidean space. -/
def symSet (W : Submodule ℝ (E n)) (A : Set (E n)) : Set (E n) :=
  {z | (fiber W A (Wᗮ.orthogonalProjectionOnto z)).Nonempty ∧
    ‖W.orthogonalProjectionOnto z‖ ≤ fiberRadius W A (Wᗮ.orthogonalProjectionOnto z)}

theorem mem_symSet (W : Submodule ℝ (E n)) (A : Set (E n)) (x : Wᗮ) (y : W) :
    (x : E n) + (y : E n) ∈ symSet W A ↔
      (fiber W A x).Nonempty ∧ ‖y‖ ≤ fiberRadius W A x := by
  simp only [symSet, mem_ofPred_eq, base_add, vertical_add]

theorem compact_symSet (hdim : 0 < finrank ℝ W) (ha : IsCompact A) :
    IsCompact (symSet W A) := by
  let D := Wᗮ.orthogonalProjectionOnto '' A
  have hd : IsCompact D := ha.image Wᗮ.orthogonalProjectionOnto.continuous
  have hpre : IsClosed {p : Wᗮ × W | ‖p.2‖ ≤ fiberRadius W A p.1} :=
    (upperSemicontinuous_fiberRadius hdim ha).IsClosed_hypograph.preimage
      (continuous_fst.prodMk continuous_snd.norm)
  have hu : UpperSemicontinuousOn (fiberRadius W A) D :=
    fun x _ b hb => (upperSemicontinuous_fiberRadius hdim ha x b hb).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨R,hR⟩ := hu.bddAbove_of_isCompact hd
  let S := {p : Wᗮ × W | p.1 ∈ D ∧ ‖p.2‖ ≤ fiberRadius W A p.1}
  have hs : IsCompact S := by
    refine (hd.prod (isCompact_closedBall (0 : W) R)).of_isClosed_subset
      ((hd.isClosed.preimage continuous_fst).inter hpre) ?_
    intro p hp
    exact ⟨hp.1,mem_closedBall_zero_iff.mpr (hp.2.trans (hR (mem_image_of_mem _ hp.1)))⟩
  let f := fun p : Wᗮ × W => (p.1 : E n) + (p.2 : E n)
  have he : symSet W A = f '' S := by
    ext z
    constructor
    · rintro ⟨hz,hr⟩
      exact ⟨(Wᗮ.orthogonalProjectionOnto z,W.orthogonalProjectionOnto z),
        ⟨(fiber_nonempty W A _).mp hz,hr⟩,decompose W z⟩
    rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact (mem_symSet W A x y).mpr ⟨(fiber_nonempty W A _).mpr hx,hy⟩
  rw [he]
  exact hs.image ((continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd))

theorem fiber_combination (W : Submodule ℝ (E n)) (ha : Convex ℝ A)
    (x y : Wᗮ) {a b : ℝ} (ha' : 0 ≤ a) (hb' : 0 ≤ b) (hab : a+b = 1) :
    a • fiber W A x + b • fiber W A y ⊆ fiber W A (a • x + b • y) := by
  rintro _ ⟨_,⟨v,hv,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩
  change (a • (x : E n) + b • (y : E n)) + (a • (v : E n) + b • (w : E n)) ∈ A
  rw [add_add_add_comm,← smul_add,← smul_add]
  exact ha hv hw ha' hb' hab

theorem convex_symSet (hdim : 0 < finrank ℝ W) (ha : IsCompact A) (ca : Convex ℝ A) :
    Convex ℝ (symSet W A) := by
  rintro z ⟨hz,hz'⟩ w ⟨hw,hw'⟩ a b hp hq hab
  simp only [symSet,mem_ofPred_eq,map_add,map_smul]
  have hsub := fiber_combination W ca (Wᗮ.orthogonalProjectionOnto z)
    (Wᗮ.orthogonalProjectionOnto w) hp hq hab
  refine ⟨(hz.smul_set.add hw.smul_set).mono hsub, (norm_add_le _ _).trans ?_⟩
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hp,Real.norm_of_nonneg hq]
  exact (add_le_add (mul_le_mul_of_nonneg_left hz' hp) (mul_le_mul_of_nonneg_left hw' hq)).trans
    (volumeRadius_combination hdim (compact_fiber W ha _) (compact_fiber W ha _)
      (compact_fiber W ha _) hz hw hp hq hsub)

theorem center_mem_symSet (W : Submodule ℝ (E n)) {x : Wᗮ} (hx : (fiber W A x).Nonempty) :
    (x : E n) ∈ symSet W A := by
  have hzero := (mem_symSet W A x 0).mpr
    ⟨hx,(norm_zero : ‖(0 : W)‖ = 0).le.trans (fiberRadius_nonneg _ _ _)⟩
  simpa using hzero

theorem nonempty_symSet (W : Submodule ℝ (E n)) (ha : A.Nonempty) :
    (symSet W A).Nonempty := by
  obtain ⟨x,hx⟩ := ha
  exact ⟨_,center_mem_symSet W ⟨_,(mem_fiber W A x).mpr hx⟩⟩

/-- Schwarz symmetrization parallel to W in positive fiber dimension. -/
noncomputable def symBody (hdim : 0 < finrank ℝ W) (X : ConvexBody (E n)) :
    ConvexBody (E n) :=
  ⟨symSet W X,convex_symSet hdim X.isCompact X.convex,compact_symSet hdim X.isCompact,
    nonempty_symSet W X.nonempty⟩

theorem coe_symBody (hdim : 0 < finrank ℝ W) (X : ConvexBody (E n)) :
    (symBody hdim X : Set (E n)) = symSet W X := rfl

theorem mem_symBody (hdim : 0 < finrank ℝ W) (X : ConvexBody (E n)) (x : Wᗮ) (y : W) :
    (x : E n) + (y : E n) ∈ symBody hdim X ↔
      (fiber W X x).Nonempty ∧ ‖y‖ ≤ fiberRadius W X x :=
  mem_symSet W X x y

theorem fiber_symBody (hdim : 0 < finrank ℝ W) (X : ConvexBody (E n)) (x : Wᗮ)
    (hx : (fiber W X x).Nonempty) :
    fiber W (symBody hdim X) x = closedBall (0 : W) (fiberRadius W X x) := by
  ext y
  rw [mem_closedBall_zero_iff]
  exact (mem_symBody hdim X x y).trans (and_iff_right hx)

theorem fiber_volume_symBody (hdim : 0 < finrank ℝ W) (X : ConvexBody (E n)) (x : Wᗮ) :
    volume.real (fiber W (symBody hdim X) x) = volume.real (fiber W X x) := by
  rcases (fiber W X x).eq_empty_or_nonempty with he | hx
  · have he' : fiber W (symBody hdim X) x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      exact (not_nonempty_iff_eq_empty.mpr he) ((mem_symBody hdim X x y).mp hy).1
    rw [he',he]
  rw [fiber_symBody hdim X x hx]
  exact volume_ball_radius hdim _

theorem fiber_measure_symBody (hdim : 0 < finrank ℝ W) (X : ConvexBody (E n)) (x : Wᗮ) :
    volume (fiber W (symBody hdim X) x) = volume (fiber W X x) :=
  (ENNReal.toReal_eq_toReal_iff' (compact_fiber W (symBody hdim X).isCompact x).measure_lt_top.ne
    (compact_fiber W X.isCompact x).measure_lt_top.ne).mp (fiber_volume_symBody hdim X x)

theorem image_symBody (T : E n →L[ℝ] E r)
    (hdim : 0 < finrank ℝ (LinearMap.ker T.toLinearMap)) (X : ConvexBody (E n)) :
    T '' (symBody hdim X : Set (E n)) = T '' (X : Set (E n)) := by
  let W := LinearMap.ker T.toLinearMap
  have hzero (y : W) : T y.val = 0 := y.property
  have he (z : E n) : T (Wᗮ.orthogonalProjectionOnto z) = T z := by
    have h := congrArg T (decompose W z)
    rw [map_add,hzero,add_zero] at h
    exact h
  ext u
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨y,hy⟩ := (show z ∈ symSet W X from hz).1
    refine ⟨(Wᗮ.orthogonalProjectionOnto z : E n) + (y : E n),hy,?_⟩
    rw [map_add,hzero,add_zero,he]
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,center_mem_symSet W ⟨_,(mem_fiber W X z).mpr hz⟩,he z⟩

theorem fiber_add (W : Submodule ℝ (E n)) (A B : Set (E n)) (x y : Wᗮ) :
    fiber W A x + fiber W B y ⊆ fiber W (A+B) (x+y) := by
  rintro _ ⟨a,ha,b,hb,rfl⟩
  change ((x : E n) + (y : E n)) + ((a : E n) + (b : E n)) ∈ A+B
  rw [add_add_add_comm]
  exact Set.add_mem_add ha hb

theorem symBody_add_le (hdim : 0 < finrank ℝ W) (X Y : ConvexBody (E n)) :
    symBody hdim X + symBody hdim Y ≤ symBody hdim (X+Y) := by
  change (↑(symBody hdim X + symBody hdim Y) : Set (E n)) ⊆ symSet W ↑(X+Y)
  rw [ConvexBody.coe_add,ConvexBody.coe_add,coe_symBody,coe_symBody]
  rintro _ ⟨z,⟨hz,hz'⟩,w,⟨hw,hw'⟩,rfl⟩
  simp only [symSet,mem_ofPred_eq,map_add]
  have hsub := fiber_add W X Y (Wᗮ.orthogonalProjectionOnto z) (Wᗮ.orthogonalProjectionOnto w)
  refine ⟨(hz.add hw).mono hsub, (norm_add_le _ _).trans ?_⟩
  exact (add_le_add hz' hw').trans
    ((volumeRadius_add hdim (compact_fiber W X.isCompact _) (compact_fiber W Y.isCompact _)
      hz hw).trans (volumeRadius_mono (compact_fiber W (X.isCompact.add Y.isCompact) _) hsub))

theorem symBody_mono (hdim : 0 < finrank ℝ W) {X Y : ConvexBody (E n)} (h : X ≤ Y) :
    symBody hdim X ≤ symBody hdim Y := by
  change symSet W X ⊆ symSet W Y
  rintro z ⟨hz,hz'⟩
  have hsub : fiber W X (Wᗮ.orthogonalProjectionOnto z) ⊆
      fiber W Y (Wᗮ.orthogonalProjectionOnto z) := fun _ hy => h hy
  exact ⟨hz.mono hsub,hz'.trans (volumeRadius_mono (compact_fiber W Y.isCompact _) hsub)⟩

theorem volumeRadius_closedBall (hdim : 0 < finrank ℝ W) {a : ℝ} (ha : 0 ≤ a) :
    volumeRadius W (closedBall (0 : W) a) = a := by
  unfold volumeRadius
  rw [Measure.addHaar_real_closedBall' volume _ ha,mul_div_cancel_right₀ _ (unit_volume_pos W).ne',
    Real.pow_rpow_inv_natCast ha hdim.ne']

/-- Every sufficiently small product of balls about the origin in X
remains in the symmetrized body. -/
theorem zero_mem_interior_symBody (hdim : 0 < finrank ℝ W) {X : ConvexBody (E n)}
    (h0 : 0 ∈ interior (X : Set (E n))) : 0 ∈ interior (symBody hdim X : Set (E n)) := by
  obtain ⟨a,ha,hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hnh (V : Submodule ℝ (E n)) :
      ∀ᶠ z in 𝓝 (0 : E n), ‖V.orthogonalProjectionOnto z‖ < a/2 :=
    V.orthogonalProjectionOnto.continuous.norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos ha))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hnh Wᗮ,hnh W] with z hx hy
  have hs : closedBall (0 : W) (a/2) ⊆ fiber W X (Wᗮ.orthogonalProjectionOnto z) := by
    intro y h
    have h' := mem_closedBall_zero_iff.mp h
    apply hball
    apply mem_closedBall_zero_iff.mpr
    exact (norm_add_le _ _).trans ((add_le_add hx.le h').trans_eq (add_halves a))
  refine ⟨⟨0,hs (mem_closedBall_self (half_pos ha).le)⟩,hy.le.trans ?_⟩
  exact (volumeRadius_closedBall hdim (half_pos ha).le).ge.trans
    (volumeRadius_mono (compact_fiber W X.isCompact _) hs)

end Dar.Schwarz
