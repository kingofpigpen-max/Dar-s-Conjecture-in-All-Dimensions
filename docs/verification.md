# What the Lean development proves

Start with [Dar.Conjecture](../Dar/Conjecture.lean). The theorem `Dar.dar_for_sets` quantifies over every positive integer and two sets in that dimension. It assumes compactness, convexity and nonempty interior for each set. The largest overlap, its positivity and a translation attaining it are conclusions. The statements of the three stability inequalities are in the same file.

Read the [types printed by Lean](lean-signatures.txt) together with the [axiom report](../axioms.txt). The proof uses the standard axioms of Lean and the pinned libraries. No step assumes Dar’s inequality in the next dimension.

## Reading the main theorem

In [Conclusion.lean](../Dar/Conclusion.lean), `Dar.planar_dar_for_sets` accepts two sets in the plane and proofs of compactness, convexity and nonempty interior. Its conclusion supplies a maximizing translation, proves that the maximum is positive, and gives Dar’s inequality. It requires no planar estimate from the caller.

[Three.lean](../Dar/Three.lean) proves the same statement in dimension three. Its theorem `Dar.best_three` deduces the value of the constant from the plane. The proof uses the impossibility of a selected affine configuration. Its only analytic premise has the form `4 ≤ j+1 → A.Estimates`. When `j=2` the premise follows by arithmetic. No estimate in a middle degree occurs.

[Descent.lean](../Dar/Descent.lean) proves an intermediate implication, `Dar.dar_conditional`. The proof of `Dar.Remaining.bound` uses `Nat.le_induction` starting at two. Its base is `model.best_plane`. Its successor step uses `Remaining.step` at the same weight. Optimization over the weight gives the additive inequality.

The intermediate argument `h : Dar.Remaining` isolates one analytic result. [Dar.local_energy_comparison](../Dar/Conjecture.lean) supplies a proof of this result with no arguments. Here is the proposition it proves.

```lean
structure Remaining : Prop where
  forms : ∀ {n : ℕ} [NeZero n] {w ε : ℝ} {K₀ L₀ A B : ConvexBody (E n)} {s t : ℝ}
    (P : RegularPair w ε K₀ L₀), 4 ≤ n → 1/2 < w → w < 1 → 0 < ε →
    0 < s → P.K = A+s • unitBall n → 0 < t → P.L = B+t • unitBall n → P.LocalMonotonicity A B
```

Lean proves [the geometric mean bound](../Dar/SumComparison.lean) for curvature densities in every dimension $n\ge 2$ and at every weight $0<w<1$. The statement [CommonMean](../Dar/CommonMean.lean) specifies the ball and mutual summand hypotheses. The [curvature estimates](../Dar/MutualSummands.lean) in degree $n-2$ give the required mutual summands by comparison of planar projections. [SummandOrder](../Dar/SummandOrder.lean) and [ParallelOrder](../Dar/ParallelOrder.lean) give the order for each summand and for enlargement by a ball. The theorem `Dar.Boundary.sum_lower` supplies both inequalities of [SumLower](../Dar/CurvatureLower.lean).

The sole field [`LocalMonotonicity`](../Dar/SmoothComparison.lean) asks for a local upper estimate for the energies of smooth closed forms. Fix an interior origin, a degree $1\le k\le n-3$ and a level $\gamma>0$. Suppose the stated curvature control holds. Given a compact subset $S$ of the open level, a period functional $\varphi$ and $\eta>0$, find a compact subset $T$ of the same level such that every representative $\omega$ of $\varphi$ satisfies

$$
\inf_{\omega'\text{ representing }\varphi} E_K(S,\omega')
\le ((1+\gamma)^{n-1-k}+\eta) E_L(T,\omega).
$$

[Remaining.of_limits](../Dar/ApproximationReduction.lean) reduces this statement to the two fields of `Dar.Boundary.Smoothing.Limits`. The first field requires the minimum on a parallel body to be bounded by the lower limit of the energies on smooth approximants. The second requires a smooth representative of a prescribed period class up to an arbitrarily small error in the energy bound for the transferred form. Each field concerns a single body. [FieldRegularity](../Dar/FieldRegularity.lean) proves the first as `lower_stable_of_round`. [GibbsPullback](../Dar/GibbsPullback.lean) proves the second as `pullbackApproximation`. The theorem `Dar.approximation_limits` combines them.

The two integrals are defined in [LevelCosts](../Dar/LevelCosts.lean). On the second body integration is restricted to points in the interior of the first.

[`Remaining.comparison`](../Dar/Descent.lean) derives [`UniformComparison`](../Dar/PositionSupports.lean) from this field and the proved curvature comparison. The constant $b>1$ works for every sufficiently small positive perturbation and is independent of the origin and the degree. [`LocalMonotonicity.comparison`](../Dar/SmoothComparison.lean) uses the curvature bound to compare both integrals on the same compact set, takes the infimum over representatives and then the supremum over compact sets.

[`Configuration.estimates_of_comparison`](../Dar/PositionSupports.lean) constructs the convergent supports in [`Configuration.Estimates`](../Dar/NoConfiguration.lean) from actual minimizing pairs. The energy estimates enter only on the individual perturbed bodies. The index from which the chosen origin is interior may depend on that origin.

Lean checks a proof of an implication with its hypotheses in scope. The command `#print axioms` reports which axioms the proof uses. It does not list ordinary theorem arguments. A conditional theorem and its application can have identical axiom reports. The following commands show where the additional premise disappears.

```lean
import Dar

#check @Dar.planar_dar_for_sets
#check @Dar.three_dar_for_sets
#print axioms Dar.three_dar_for_sets
#print Dar.Configuration.Estimates
#check @Dar.Configuration.impossible
#check @Dar.dar_conditional
#print Dar.Remaining
#check @Dar.no_line_of_drop
#check @Dar.high_of_drop
#print Dar.Configuration
#check @Dar.affine_of_drop
#check @Dar.Configuration.degree_odd
#print Dar.Vanishing.Levels.Facts
#print axioms Dar.dar_conditional
#check @Dar.local_energy_comparison
#check @Dar.induction_step
#check @Dar.dar_for_sets
#print axioms Dar.dar_for_sets
#check @Dar.fmp_for_sets
#print axioms Dar.fmp_for_sets
#check @Dar.weighted_for_sets
#check @Dar.wulff_for_sets
#check @Dar.best_stability_constants
```

## Results on actual convex bodies

The coordinates in `Dar.Space n` are functions from `Fin n` to the real numbers with product Lebesgue measure. The Euclidean representation uses a volume-preserving linear equivalence. A `Dar.Bodies n` stores the maximum as a real number together with proofs that it is positive, is attained and dominates every translate. [Attainment.lean](../Dar/Attainment.lean) constructs this record from ordinary convex-body hypotheses.

| Part of the paper | Verified statement | Source |
| --- | --- | --- |
| Theorems 1.1 and 1.3 | The step compares consecutive infima for every dimension starting at two. The planar value therefore propagates through all higher dimensions. | [Induction](../Dar/Descent.lean), [step](../Dar/Corollaries.lean), [set statements](../Dar/Conjecture.lean) |
| Theorem 1.1 in dimension one | Every compact convex set with interior is an interval and the desired inequality holds. | [Intervals](../Dar/Intervals.lean) |
| Theorem 1.2 | The mixed area formula, relative Bonnesen inequality, two containment radii and a translated inclusion give the planar estimate. | [PlanarBase](../Dar/PlanarBase.lean), [PlanarGeometry](../Dar/PlanarGeometry.lean), [Radii](../Dar/Radii.lean), [Dilation](../Dar/Dilation.lean) |
| Examples in Section 1 | The inequality holds for boxes with arbitrary positive side lengths and arbitrary origins. The crossed cubes attain equality. | [Boxes](../Dar/Boxes.lean) |
| Theorem 1.3 in the decreasing direction | Taking a product with the two intervals preserves the quotient. The infima decrease with dimension and the planar infimum equals one. The envelope recovers the additive inequality, including the endpoint case. | [Products](../Dar/Products.lean), [Induction](../Dar/Induction.lean), [Envelope](../Dar/Envelope.lean), [Conclusion](../Dar/Conclusion.lean) |
| Proposition 1.8 and Lemma 3.2 | The right derivative of overlap includes the minimum of the two velocities on the common normals. Maximum position is equivalent to two balanced measures with the stated contact supports. | [Contact](../Dar/Contact.lean), [ContactPosition](../Dar/ContactPosition.lean), [WulffContacts](../Dar/WulffContacts.lean) |
| Proposition 1.11 and Lemma 3.1 | The infimum is attained for every admissible weight, including when the infimum equals one. The proof bounds a sequence by maximal determinant coordinates and controls overlap by symmetric difference. | [Coarse](../Dar/Coarse.lean), [Lower](../Dar/Lower.lean), [Rounding](../Dar/Rounding.lean), [Normalization](../Dar/Normalization.lean), [Compactness](../Dar/Compactness.lean), [Minimum](../Dar/Minimum.lean) |
| Proposition 1.11 and Lemma 3.3 | Wulff perturbations give the two integrated stationarity equations. Each normalized minimizing pair below one has nonzero contact measures, independent of maximum position. The intersections are translates in dimension at least two. | [Competitor](../Dar/Competitor.lean), [Stationarity](../Dar/Stationarity.lean), [Nonzero](../Dar/Nonzero.lean), [Uniqueness](../Dar/Uniqueness.lean) |
| Rank in Sections 4 and 5 | The two support spans have positive dimension. Their smaller dimension is the rank of the pair. In the line case one measure is a sum of two equal positive antipodal atoms. | [Rank](../Dar/Rank.lean) |
| Projection part of Proposition 1.9 | Given a strict drop and a normalized minimizer, the estimate holds for every unit direction. The same linear map represents both projected bodies in the lower dimension. | [Projection](../Dar/Projection.lean), [ProjectedPair](../Dar/ProjectedPair.lean), [ProjectionBound](../Dar/ProjectionBound.lean) |

For the first variation, the proof bounds the maximum overlap of the perturbed pair at a possibly new maximizing translation. The vanishing first moment of the appropriate contact measure removes this translation from the bound. [FirstVariation.lean](../Dar/FirstVariation.lean) applies differentiation at a local minimum. [AreaTest.lean](../Dar/AreaTest.lean) gives simultaneous continuous approximations to a singleton test for all finite measures. Consequently the stationarity equations also apply to atoms.

## The rank-one exclusion

[PrismSlab.lean](../Dar/PrismSlab.lean) enlarges the first body to a slab perpendicular to the contact line. The second body has volume at most one in every translate of that slab. After both bodies are cut at equal volume fractions, [DivisionWindows.lean](../Dar/DivisionWindows.lean) bounds the sum of three independently maximized overlaps by compressing their three intervals inside the second body. The strict tangent inequality for the logarithm then gives equality for the sum volume and maximum overlap of the middle pair.

[Thin.lean](../Dar/Thin.lean) places inner and outer cylinders about the median sections. Applying the lower-dimensional bound to the bases and the interval bound to the heights gives the reverse inequality for the two best constants. This proves `Dar.no_line_of_drop`. The theorem `Dar.high_of_drop` chooses a least-rank minimizer and proves that its rank would be at least two under a strict drop. Neither theorem uses `Remaining`. The older abstract formulation in [Cuts.lean](../Dar/Cuts.lean) is independent of this argument.

## Further geometric results

* [The contact envelope](../Dar/PrismEnvelope.lean) is the intersection of the supporting half-spaces determined by the first contact measure. Removing a small cap lying inside this envelope would subtract its full volume from the maximum overlap by [Brunn–Minkowski concavity](../Dar/PrismTruncation.lean). [Two-piece rigidity](../Dar/Deletion.lean) rules this out. This proves [Proposition 1.12](../Dar/PrismContacts.lean), including [the obstruction to strict convexity](../Dar/StrictFaces.lean). [PrismPath.lean](../Dar/PrismPath.lean) constructs paths from the lower level set to the support of the first contact measure.
* For Lemma 4.1, [discretization](../Dar/AreaSampling.lean), [polytope realization and convergence](../Dar/AreaApprox.lean), [the facet inequality](../Dar/FacetDensity.lean) and [passage to densities](../Dar/AreaLimit.lean) prove the [surface area density inequality](../Dar/AreaDensity.lean). Combining it with [the Euler identities for densities](../Dar/StationaryDensity.lean) yields [the measure comparison](../Dar/AreaComparison.lean). For Proposition 1.9, [FacetAtom](../Dar/FacetAtom.lean) equates each surface-area atom with the Hausdorff measure of the exposed face. [FacetCoordinates](../Dar/FacetCoordinates.lean) puts both faces in common coordinates while preserving their volumes and that of their sum. [FacetBound](../Dar/FacetBound.lean) gives the comparison by the lower-dimensional estimate.
* [Theorem 1.13](../Dar/Alternative.lean) gives the equivalent product estimate on finite balanced measures, including measures on proper subspaces. The theorem [`Dar.dual_product`](../Dar/Corollaries.lean) derives this estimate in every positive dimension.

## From a least-rank minimizer to a contradiction

Under a strict drop, [Descent](../Dar/Descent.lean) constructs an actual [configuration](../Dar/Configuration.lean). The following results do not assume `Dar.Remaining`.

1. [Quantiles](../Dar/Quantile.lean) specify complementary caps of arbitrary positive volume fractions. [Valuation](../Dar/CutValuation.lean) and [locality](../Dar/OldBoundary.lean) identify the inherited area measures after the new faces are removed. [Weak continuity](../Dar/OldContinuity.lean) and [dominated approximation](../Dar/CapMeasure.lean) give a [continuous vector integral](../Dar/CapMap.lean) for the Radon–Nikodym lift of the contact measure.
2. [Pure cuts](../Dar/PureCut.lean) give two minimizing pairs with the required maximizing intersections and contact data. The argument uses a direct inclusion of the two cut sums in opposite half-spaces. It only needs the volume conclusion for the sums. The proof of the stronger translation assertion for the sums in Lemma 3.4 is outside this formal argument.
3. [Admissibility](../Dar/FeasibleLimit.lean) is closed under convergence by the [mixed volume identity](../Dar/SelectionMatrix.lean). [Compactness](../Dar/WidthCompact.lean) gives a [least sum of widths](../Dar/SelectionMinimum.lean). [Rigidity](../Dar/WidthRigidity.lean) makes the cap moment nonzero on the sphere of the contact span. [Homotopy to the odd map at half volume](../Dar/CapDegree.lean) gives an odd degree, using PaperLib’s sphere degree theorem. [Hemisphere extension](../Dar/Hemisphere.lean) and [shrinking caps](../Dar/CapLimit.lean) produce [common supporting directions](../Dar/SelectedFaces.lean).
4. The [cylinder formula](../Dar/Cylinder.lean), [orthogonal disintegration](../Dar/Disintegration.lean), [Schwarz symmetrization](../Dar/Schwarz.lean) and [variation of the cylinder](../Dar/CylinderVariation.lean) preserve the [minimum](../Dar/Rearrangement.lean) and the [selection constraint](../Dar/Transfer.lean). The [affine radii](../Dar/AffineFibers.lean) hold for a [selected pair](../Dar/SymmetricChoice.lean) of the same contact rank.
5. [Lemma 6.1](../Dar/Normals.lean) follows from [mixed area comparison](../Dar/MixedAreaBound.lean), [Aleksandrov–Fenchel](../Dar/Connected.lean), [support closure](../Dar/SupportClosure.lean) and [the connectedness of the complement](../Dar/Complement.lean). For arbitrary cuts, [CapError](../Dar/CapError.lean) bounds the excess in the sum of the two normalized overlap contributions.
6. [Lemma A.1](../Dar/SmallCap.lean) uses the [limits of the two pieces](../Dar/CapLimits.lean), [normalization](../Dar/CapCompact.lean), a [bound on perturbations](../Dar/CapPerturb.lean) and the [limiting constraint](../Dar/CapConstraint.lean). The contradiction is a [loss of rank](../Dar/RankLimit.lean). The [finite estimates](../Dar/FiniteDirection.lean), [limiting normals](../Dar/CapDirection.lean), [maximizing shifts](../Dar/MaximumSet.lean) and [subsequence arguments](../Dar/CapCluster.lean) provide the main estimates for Lemma A.2.
7. [Reduced singular homology](../Dar/Singular.lean) realizes the abstract groups on sets. [Alexander duality](../Dar/SphereDuality.lean) gives [vanishing in the end degrees](../Dar/SphereVanishing.lean). The [deformations](../Dar/LevelRestriction.lean) and [neighborhood retractions](../Dar/ShearNear.lean) supply the geometric input to the [natural change of degree](../Dar/Shift.lean).
8. [Limiting directions](../Dar/LimitDirection.lean) and a [packing argument](../Dar/GenericOrigin.lean) give a [regular choice of origin](../Dar/Difference.lean). A [continuous separating field](../Dar/SeparatingField.lean) defines a [short step](../Dar/TangentStep.lean) into a higher level. A [common scalar-product test](../Dar/ProjectedLevel.lean) gives a [global homotopy](../Dar/CutoffMap.lean) which excludes fixed points outside the lower level.
9. [Transfer to the sphere of the contact span](../Dar/LevelTransfer.lean) gives a nonempty open set with trivial reduced homology. The [graph argument](../Dar/GraphExcision.lean) uses excision and the Künneth formula to show that the map acts by zero on positive-dimensional real homology. [Change of coefficients](../Dar/GraphCoefficients.lean) and the [degree theorem](../Dar/GraphDegree.lean) contradict odd degree. [NoConfiguration.lean](../Dar/NoConfiguration.lean) combines these steps. The earlier abstract Euler characteristic argument is no longer needed in the proof.

## The higher-dimensional induction step

### Perturbation and regularity

[Appendix B](../paper/Dar_inductive_proof.tex) uses a positive parameter to select a limiting pair. [PerturbedMinimum](../Dar/PerturbedMinimum.lean) and [PerturbedConvergence](../Dar/PerturbedConvergence.lean) give existence and convergence after separate translations. The reference pair must minimize the unperturbed quotient. [PerturbedArea](../Dar/PerturbedArea.lean) proves the first measure identity in (B.2). Interchange the bodies and the contact measures for the second. [PerturbedComparison](../Dar/PerturbedComparison.lean) gives the resulting estimate for the intersection. [PerturbedFactor](../Dar/PerturbedFactor.lean) controls its limit.

The paper uses spherical curvature matrices to obtain a ball summand. The formal proof gives an alternative argument for the existence of a positive radius. It does not assert the particular value of the radius in the paper.

1. For a body containing the origin in its interior set $F_K=h_K^2/2$. At a nonzero vector $x$ the [subdifferential](../Dar/PolarSubgradient.lean) of $F_K$ is the exposed face in direction $x$ dilated by $h_K(x)$.
2. On a sector the [length of each radial segment](../Dar/PolarAngular.lean) is the product of a support value and a radial value. Both have positive upper and lower bounds on the unit sphere. [PolarSurface](../Dar/PolarSurface.lean) compares the surface area with the spherical measure of the reverse radial Gauss image. [PolarComparison](../Dar/PolarComparison.lean) deduces domination of the Monge–Ampère measures.
3. The [determinant estimate](../Dar/RollingDet.lean) and [second differences](../Dar/RollingCompare.lean) give a lower bound almost everywhere. [RollingJensen](../Dar/RollingJensen.lean) passes to strong convexity. The resulting [tangent balls](../Dar/Rolling.lean) give a common positive radius on each body. [PerturbedRolling](../Dar/PerturbedRolling.lean) applies the criterion to both bodies of every perturbed minimizer.

[BoundaryLift](../Dar/BoundaryLift.lean) identifies surface area with the image of Hausdorff measure on the boundary under the outer normal map when the origin is interior. [BoundaryShift](../Dar/BoundaryShift.lean) removes the restriction on the origin. The measure `joint K` records both the normal and the boundary point.

[BoundaryCut](../Dar/BoundaryCut.lean) splits this measure under a hyperplane cut. [Grid](../Dar/Grid.lean) proves that successive cuts reduce the problem to bodies of arbitrarily small diameter. [BoundaryTransport](../Dar/BoundaryTransport.lean) proves Lemma B.3 for integrable local majorants. A majorant need only control the displacement of nearby points. This formulation avoids choosing a point in each moving face.

[BoundaryDerivative](../Dar/BoundaryDerivative.lean) computes the volume derivative of a body moving inward. [BoundaryRate](../Dar/BoundaryRate.lean) applies the local bound to the smaller of the two supporting plane displacements. [BoundaryLower](../Dar/BoundaryLower.lean) compares the quotient after this variation. [BoundaryMinimax](../Dar/BoundaryMinimax.lean) selects one position for every compatible triple of tests. In [Proposition B.4](../Dar/BoundaryInequality.lean), all coefficients are multiplied by the positive denominator of the perturbed quotient.

[PerturbedUnique](../Dar/PerturbedUnique.lean) proves that the two measures on the normal sphere are independent of the maximum position. [BoundaryShares](../Dar/BoundaryShares.lean) proves that these measures admit a lift, and the proposition works with any such lift. [BoundaryRegular](../Dar/BoundaryRegular.lean) combines these statements in `regular_exists`. Its hypotheses are the dimension, the range of the weight, a normalized reference pair and a positive perturbation parameter.

[PositionReflection](../Dar/PositionReflection.lean) shows that the relative displacement of the intersection and the second summand lies in the span of the first contact measure. [PositionEstimate](../Dar/PositionEstimate.lean) passes the boundary inequality for positive parts of affine functions to the limit. [PositionAligned](../Dar/PositionAligned.lean) rules out displacement of the intersection relative to the first summand, completing the position argument of Appendix K.

### Boundary decomposition and the matrix estimate

[CouplingBody](../Dar/CouplingBody.lean) proves Lemma D.1 for each regular pair. [CouplingFaces](../Dar/CouplingFaces.lean) checks the face and barycenter conditions under disintegration. [RollingNormal](../Dar/RollingNormal.lean) gives a Lipschitz extension of the unit normal for a body with a ball summand.

[RayTransfer](../Dar/RayTransfer.lean) maps exceptional sets on normal rays to null cones over the boundary. [RayDifferentiable](../Dar/RayDifferentiable.lean) applies Rademacher’s theorem and transport along rays. [RollingShape](../Dar/RollingShape.lean) proves that the resulting shape operator is self-adjoint, nonnegative and bounded by the reciprocal rolling radius. [RollingTaylor](../Dar/RollingTaylor.lean) proves the two strict quadratic tests underlying (E.3). [RollingPatch](../Dar/RollingPatch.lean) identifies boundary area on the contact sector, and [RollingLocal](../Dar/RollingLocal.lean) identifies the shape operators on its open patch.

[WedgeDiagonal](../Dar/WedgeDiagonal.lean) and [WedgeOrder](../Dar/WedgeOrder.lean) pass simultaneous diagonalization by congruence to exterior powers. [WedgeDisplacement](../Dar/WedgeDisplacement.lean) constructs an attainable quadratic cost for the sum of two displacements. [WedgeMeans](../Dar/WedgeMeans.lean) gives the two bounds used in Lemma E.1. [CurvatureHull](../Dar/CurvatureHull.lean) uses finite-dimensional convex hull membership of an integral to average the costs, even when the set of admissible data is not closed. [CurvatureFaces](../Dar/CurvatureFaces.lean) and [CurvatureEstimate](../Dar/CurvatureEstimate.lean) give the required inequalities for the conditional expectations at almost every contact and sum point.

[PowerGap](../Dar/PowerGap.lean) proves Lemma E.2 by the spectral theorem and a variational formula for the resolvent. [MeanComparison](../Dar/MeanComparison.lean) then gives a uniform bound assuming the geometric inequalities of Proposition E.3. [CurvatureFirst](../Dar/CurvatureFirst.lean) proves the initial density estimates. [CurvatureComparison](../Dar/CurvatureComparison.lean) derives the strict comparison at contacts and [CurvatureControl](../Dar/CurvatureControl.lean) controls the integral over the entire second boundary. [SumComparison](../Dar/SumComparison.lean) supplies the lower bound used in these arguments, including (E.5).

[SummandChange](../Dar/SummandChange.lean) proves the surface change of variables under addition of a body with Lipschitz support points and the stated derivative properties. [EllipsoidArea](../Dar/EllipsoidArea.lean) expands the resulting integral in powers of the dilation parameter. [ParallelLimit](../Dar/ParallelLimit.lean) proves convergence of the curvature integrals over the strict contact sector as the radius of the parallel body tends to zero.

[FaceInterior](../Dar/FaceInterior.lean) proves that the joint measure of a parallel body gives full measure to pairs in which the point belongs to the relative interior of the exposed face. [FaceMean](../Dar/FaceMean.lean) proves the scaling and quotient argument for the mean on an individual face. [PrekopaSegment](../Dar/PrekopaSegment.lean) proves comparison along a segment for positive matrix paths under a differential inequality. [Prekopa](../Dar/Prekopa.lean) proves its integral counterpart for a positive matrix weight satisfying the block curvature condition in a bounded open convex set. [PrekopaApplication](../Dar/PrekopaApplication.lean) gives the result for an exterior power of a positive definite affine matrix multiplied by a positive, twice continuously differentiable, log-concave function. It also proves integrability on the fibers. [SectionAreaFormula](../Dar/SectionAreaFormula.lean) establishes the projected area formula, and [SectionAddition](../Dar/SectionAddition.lean) gives the local addition law for sections. The proof for the actual curvature densities uses the midpoint identity and the local integral representations described below.

[ChartMean](../Dar/ChartMean.lean) reduces `CommonMean` to [CommonCharts](../Dar/CommonCharts.lean). The proof handles exterior degree zero by the scalar density inequality and common facets by vanishing of the shape operator. For positive degrees below the top degree, the condition at a nonfacet normal asks for either null endpoint forms or a common integral representation satisfying a midpoint identity. [AffineMidpoint](../Dar/AffineMidpoint.lean) extends the inverse transverse form to an affine map under this identity. [TransverseMean](../Dar/TransverseMean.lean) then proves the comparison using the matrix integral theorem.

[SectionShape](../Dar/SectionShape.lean) computes the determinant for a family of parallel sections after adding an ellipsoid. [ChartDensity](../Dar/ChartDensity.lean) constructs a jointly measurable density from positive local combinations of measures. It has a twice continuously differentiable representative in the parameters outside a single null set of normals. [ChartConcave](../Dar/ChartConcave.lean) transfers the density inequality to an injective chart for each fixed pair of parameters and weight. [ChartLog](../Dar/ChartLog.lean) gives one exceptional set for all parameters and weights. [SectionDense](../Dar/SectionDense.lean) constructs a joint extension from the sampled operators. [SiteCover](../Dar/SiteCover.lean) and [ChartAssembly](../Dar/ChartAssembly.lean) reduce the global chart condition to a local one on a countable cover.

[MixedLimit](../Dar/MixedLimit.lean) proves a convergence statement for the Hessians of Schwartz functions. It uses [weak type interpolation](../Dar/MixedInterpolation.lean), [Riesz transforms](../Dar/MixedRiesz.lean) and [volume-preserving dilations](../Dar/MixedDilation.lean). [MixedLocalized](../Dar/MixedLocalized.lean) extends the convergence to compactly supported functions with Lipschitz continuous gradients by convolution. The statement concerns the entries needed in the proof of the midpoint identity. It does not assert the full weak type estimate of Lemma I.2.

[SymmetricSections](../Dar/SymmetricSections.lean) proves differentiation at strict contacts. [SectionRound](../Dar/SectionRound.lean) constructs a linear map with a prescribed restriction to a subspace. [SectionProfile](../Dar/SectionProfile.lean) applies this construction to symmetric sections. [SectionRescale](../Dar/SectionRescale.lean) and [SectionFirstMoment](../Dar/SectionFirstMoment.lean) control the rescaled Hessian in the horizontal directions. [MatchedRows](../Dar/MatchedRows.lean) proves the inverse midpoint identity from convergent rows and matched gradients, using [convergence in measure](../Dar/FullMeasureLimit.lean). [SectionCauchy](../Dar/SectionCauchy.lean) supplies the Cauchy estimate in each section. [GraphExtension](../Dar/GraphExtension.lean) and [GraphMatching](../Dar/GraphMatching.lean) give compatible rows along the parameter segment. [SectionUniform](../Dar/SectionUniform.lean) uses a fixed normalization, so that [SectionSubdivision](../Dar/SectionSubdivision.lean) applies with a common step size. This proves [MidpointInput](../Dar/MidpointInput.lean) in [GraphSegment](../Dar/GraphSegment.lean).

### The estimate in middle degrees

[FormSectionEstimate](../Dar/FormSectionEstimate.lean) proves the estimate in compatible charts. [FormPathHarmonic](../Dar/FormPathHarmonic.lean) derives the sign of the integral of the derivative for a smooth support path and a form satisfying the indicated equations. [LevelCosts](../Dar/LevelCosts.lean) proves a comparison for local integrals using [an infimum followed by a supremum](../Dar/CompactInfimum.lean). [NormalFields](../Dar/NormalFields.lean) gives finite tests for classes extending to a neighborhood. [NormalPeriods](../Dar/NormalPeriods.lean) uses a compactly supported dual form to estimate a period on the sphere. [BallMeasure](../Dar/BallMeasure.lean), [BallOrder](../Dar/BallOrder.lean) and [CostPeriod](../Dar/CostPeriod.lean) transfer this estimate to the first body by comparison with a ball summand.

[GaussPeriods](../Dar/GaussPeriods.lean) and [GaussEnergy](../Dar/GaussEnergy.lean) prove a period bound under geometric and energy hypotheses. [FormFlux](../Dar/FormFlux.lean) proves the pointwise divergence calculation from parallel frame and curvature data. [FormStokes](../Dar/FormStokes.lean) uses Stokes’ theorem for the integral estimate. [FormMinimum](../Dar/FormMinimum.lean) proves monotonicity under hypotheses on the family of energies and the flux limits of minimizers. [FormProjection](../Dar/FormProjection.lean) treats minimization over the closure of the perturbation space. [FormGraph](../Dar/FormGraph.lean) reduces the approximation to a bounded commutator estimate. [FormMollify](../Dar/FormMollify.lean) and [FormPairing](../Dar/FormPairing.lean) prove local estimates for convolutions in Euclidean space. [FormMonotonicity](../Dar/FormMonotonicity.lean) and [FormApproxMinimum](../Dar/FormApproxMinimum.lean) give comparison under smoothness and approximation hypotheses. [FormNormalMinimum](../Dar/FormNormalMinimum.lean) gives a compact comparison in the original period class for smooth support functions with a regular zero level, subject to the stated graph approximation. [FormOperatorNormal](../Dar/FormOperatorNormal.lean) derives the normal estimate from the existence of smoothing operators on the regular levels. [FormMirrorGlobal](../Dar/FormMirrorGlobal.lean) gives the estimates at the boundary of each regular level by reflection. [FormSmoothMinimum](../Dar/FormSmoothMinimum.lean) proves the resulting smooth estimate without an approximation hypothesis.

For dimensions at least four, [Vanishing.lean](../Dar/Vanishing.lean) proves that the specified period bounds, finite-energy representatives, monotonicity and approximation estimates imply the vanishing of the inclusion maps in degrees 1 through `n − 3`. [NormalGlue](../Dar/NormalGlue.lean) identifies the infima obtained before and after restricting the open set about a compact set. [FormNormalSmooth](../Dar/FormNormalSmooth.lean) reduces the smooth case to estimates in local coordinates. [IntersectionDifferential](../Dar/IntersectionDifferential.lean) compares the derivative of the transferred normal with the shape operator of a parallel body. [IntersectionMajorant](../Dar/IntersectionMajorant.lean) separates the regular patch from the edge. [IntersectionEdge](../Dar/IntersectionEdge.lean) proves that the mass of the edge tends to zero. [IntersectionComparison](../Dar/IntersectionComparison.lean) passes to the original level using the two estimates described above.

### Approximation on a parallel body

The proof of Theorem C.4 in the paper uses a weakly closed form followed by approximation. The Lean proof works directly with smooth representatives and their periods. It uses an elementary fact about the infimum of a nonnegative quadratic form $Q$ with associated bilinear form $R$. Suppose that for each test $x$ in the class and each $\varepsilon>0$ there is a representative $y$ in the same class with

$$
Q(y)\le C,\qquad R(y,x)\le\sqrt{B Q(x)}+\varepsilon .
$$

The constant $C$ must be independent of the test and of its accuracy. Apply the definition of the infimum to $(1-t)x+ty$ and let $Q(x)$ decrease to the infimum $m$. After sending $\varepsilon$ to zero, divide by $t>0$ and let $t$ tend to zero. This gives $m\le\sqrt{Bm}$, hence $m\le B$. See [ActionMinimum](../Dar/ActionMinimum.lean) and [LocalMixedMinimum](../Dar/LocalMixedMinimum.lean).

* For the lower bound the bodies vary. [GaugeSequence](../Dar/GaugeSequence.lean) supplies a common domain. [FieldPairLimit](../Dar/FieldPairLimit.lean) controls the mixed integral for a fixed test. [FieldApprox](../Dar/FieldApprox.lean) chooses smooth representatives and [FieldRegularity](../Dar/FieldRegularity.lean) gives the lower bound.
* For the upper bound [ControlledPullback](../Dar/ControlledPullback.lean) controls the transferred form and [GibbsSmoothReps](../Dar/GibbsSmoothReps.lean) preserves the prescribed periods. [GibbsWeightedEnergy](../Dar/GibbsWeightedEnergy.lean) bounds the energy uniformly. [GibbsRepLimit](../Dar/GibbsRepLimit.lean) passes to the limit for each test. [GibbsPullback](../Dar/GibbsPullback.lean) applies the local infimum argument.

Both proofs use [averaging on the radial domain](../Dar/GibbsAverageEnergy.lean), the [integral estimate along rays](../Dar/RayIntegral.lean) and the [weighted homotopy estimate](../Dar/WeightedHomotopy.lean).

## Stability and sharpness

| Corollary | Exact scope |
| --- | --- |
| [1.4](../Dar/StrongStability.lean) | All volume ratios, the minimum over translations, the two lower bounds for the deficit and the Figalli–Maggi–Pratelli estimate. |
| [1.5](../Dar/Weighted.lean) | Arbitrary common positive volume, the full stated range of weights and a translation attaining the claimed bound. |
| [1.6](../Dar/Wulff.lean) | Arbitrary volumes. The perimeter ratio is expressed as the first mixed volume of the two unit-volume dilates. [Mixed.lean](../Dar/Mixed.lean) proves the coefficient bound via Aleksandrov–Fenchel and the volume polynomial. [SetPerimeter](../Dar/SetPerimeter.lean) identifies the right derivative with the first mixed coefficient for the original sets. |
| [1.7](../Dar/BestStability.lean) | Existence and bounds of both least constants. The [box calculations](../Dar/SharpBoxes.lean) and [second derivatives](../Dar/SharpRatio.lean) give the lower bounds. The [profile](../Dar/SharpProfile.lean) and [weighted optimum](../Dar/WeightedOptimal.lean) hold in even dimensions. |

For Corollaries 1.4–1.6 the general implications use `∀ Q : Bodies n, Q.Bound` in a single dimension. [Dar.dar](../Dar/Conjecture.lean) supplies this theorem. All estimates concern convex bodies. The statements for general measurable sets and the Wulff inequality for arbitrary sets of finite perimeter are outside their scope.

## Reproducing the audit

Run `sh scripts/verify.sh` from the repository root. The script builds the project with Lake, checks the declarations listed in [Check.lean](../Check.lean), rejects unrecognized axioms and compares the freshly generated files with both committed reports. [Inspect.lean](../Inspect.lean) contains the commands for inspecting the hypotheses. The dependency versions are fixed in [the manifest](../lake-manifest.json).

The local verification used Lean 4.36.0 and a build of the project with cached dependencies. The pinned PaperLib checkout has some paths differing only in capitalization. On the case-insensitive verification volume Git reported 30 such paths as modified. None belonged to the imported PaperLib modules. A case-sensitive filesystem avoids this upstream checkout warning.

A separate kernel replay succeeded for all 934 project modules and the root import module. The combined parallel invocation of `leanchecker` exited with a segmentation fault on the verification machine. Running Lean’s `LeanChecker.replayFromImports` routine in a separate process for each module succeeded. This rechecks each module against its imported environment using Lean’s own kernel. It leaves the hypotheses of every theorem unchanged.

[The replay script](../scripts/replay.sh) invokes [a small Lean driver](../scripts/Replay.lean) for each module. Run it on the main statements or on the full library.

```sh
sh scripts/replay.sh Dar.Conjecture Dar.Corollaries Dar.BestStability
sh scripts/replay.sh
```

The audit checks project declarations against their imported environments. It relies on Lean’s kernel and the pinned dependency builds. It does not independently recheck the whole dependency tree. The recorded run used a local checkout with cached dependencies. A separate build starting from a fresh clone was not performed. The audit concerns the Lean statements. It does not certify every sentence of the PDF or replace peer review.
