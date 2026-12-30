# Counting represented sectors with only maximal proper constant terms

`HasMaximalSectorCount` fixes induction data, a maximal split torus, a cocharacter and a frame. For every compact open finite level whose image lies in the chosen compact, consider a submodule $W$ whose level-fixed discrete part lies in the closed span of orthonormal discrete eigenrows. Each row must have an automorphic representative as in `RepresentsEigenrow`, and its constant terms must vanish at all standard parabolics missing at least two simple roots. The conclusion is `EigenrowBoundOn` for $W$ at that level. The polynomial can depend on the level and the sector.

## Analytic premises and proof

`IsMaximalFaceCompact.sector_count` assumes discrete trace class on each maximal standard Levi and five analytic statements.

* `InducedFormSmoothStatement` supplies smooth differentiation of the induced sections.
* `BoundaryRestrictionStatement` supplies restriction to the norm-one Levi and the compact subgroup.
* `CuspidalHeightSectionStatement` places sections with vanishing smaller terms in the inducing forms.
* `MaximalRadialStatement` provides a common adapted frame and the height equations.
* `MaximalCutoffIntegrabilityStatement` gives one threshold for the one-sided cutoff products.

The proof chooses the frame and the positive speeds before the level or family of rows. `MaximalFaceLevel` converts the vanishing conditions and cutoff statement into joint high integrability. `MaximalFaceGrowth` gives both scalar ray estimates, with a common exponent for the family on each face. `MaximalFaceSpan` then transfers the Levi trace estimate to a polynomial bound for the boundary modes at every initial coordinate. The counting result follows by applying the common truncation ray and compression argument of `MaximalFaceLevel`.

## Residual and low-rank consequences

`HasMaximalSectorCount.traceClass` assumes lower vanishing for represented unit eigenrows of spectral value at least one in irreducible residual summands. For an arbitrary compact open level, the proof passes to a smaller compact open level inside the chosen compact. It chooses the joint finite basis of `ResidualJointBlocks`, applies `ResidualAutomorphicRows` to obtain representatives, and counts the resulting sector. Monotonicity returns the estimate to the original level. The residual count criterion in `ResidualTraceClass` yields discrete trace class.

In relative semisimple rank at most one there are no proper faces missing at least two roots. Every maximal face is the minimal Levi, whose canonical quotient is compact. Hence `canonicalTraceClass_of_maximal_faces` needs just the five analytic inputs in this range. In rank at most two, `intrinsicStandardRootData` identifies the simple roots of each maximal Levi with a set of cardinality at most one. Applying the preceding result on each such Levi proves `IsMaximalFaceCompact.sector_count_of_rank_le_two` under the same five inputs. In rank two the ambient sector still requires vanishing of the minimal constant term.
