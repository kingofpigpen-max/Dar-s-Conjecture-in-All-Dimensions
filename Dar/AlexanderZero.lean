module

public import Dar.SphereChart
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.NeighborhoodCohomology

@[expose] public section

/-!
# Neighborhood cohomology of a connected set in degree zero

The connected set need not be locally connected. Inside each open
neighborhood we take the component which contains the set. This gives
a cofinal family of path-connected open neighborhoods.
-/

open CategoryTheory Limits TauCeti AlgebraicGeometry Set Topology

namespace Dar.Vanishing

/-- Relative neighborhood cohomology in degree zero vanishes for a
connected set relative to a nonempty subset. -/
theorem nbhd_zero_of_connected {X : TopCat.{0}} [LocallyPathConnectedSpace X]
    {A B : Set X} (ha : _root_.IsConnected A) (hb : B.Nonempty) (hba : B ⊆ A) :
    IsZero (nbhdCohomology X A B 0) := by
  obtain ⟨x,hx⟩ := hb
  rw [IsZero.iff_id_eq_zero]
  refine nbhdCohomology_hom_ext fun P => ?_
  rw [Category.comp_id,comp_zero]
  let U := connectedComponentIn P.U x
  have ho : IsOpen U := P.isOpen_U.connectedComponentIn
  have hs : A ⊆ U := ha.isPreconnected.subset_connectedComponentIn (hba hx) P.subset_U
  have hc : _root_.IsConnected U := isConnected_connectedComponentIn_iff.mpr (P.subset_U (hba hx))
  let Q : OpenNhdPair X A B := ⟨U,U ∩ P.V,ho,ho.inter P.isOpen_V,hs,
    subset_inter (hba.trans hs) P.subset_V,inter_subset_left⟩
  have hPQ : P ≤ Q := ⟨connectedComponentIn_subset _ _,inter_subset_right⟩
  let R := TopPair.ofInclusion Q.V_subset_U
  let : PathConnectedSpace R.fst :=
    isPathConnected_iff_pathConnectedSpace.mp (ho.isConnected_iff_isPathConnected.mp hc)
  let : Nonempty R.snd := ⟨⟨x,Q.subset_V hx⟩⟩
  have hzero := isZero_singularCohomology_of_isZero_rat R 0
    (relative_zero_of_pathConnected R ratMod)
  rw [← singularCohomologyMap_comp_nbhdCohomologyι 0 hPQ,
    hzero.eq_of_tgt (TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPQ) 0) 0,zero_comp]

end Dar.Vanishing
