# Restriction to a finite set of compact types

This is a sufficient condition for absolute integrability of the split terms in Arthur, *A stable trace formula I. General expansions*, §3, pp. 47–49, (3.14)–(3.15). A test may involve a fixed finite block even when estimates for the weights on the full Hilbert space would depend on additional compact types.

`BlockWeight.project` sums the orthogonal projections onto the selected basis lines. `BlockWeight.restrict` takes the entries of a given operator $R$ on this block. Expanding the two sums of rank-one maps shows that its action is $PRP$, where $P$ is the projection. If $A$ is the trace-class action of the test and $PA=AP=A$, cyclicity gives
$$
\operatorname{tr}(PRPA)=\operatorname{tr}(PRA)=\operatorname{tr}(RAP)=\operatorname{tr}(RA).
$$
Thus the weight can send vectors outside the block.

For each spherical label and each intermediate Levi, `SectionFamily.TestBlock` requires a countably indexed basis with measurable group coefficients and a finite selection independent of the relative twist. The test must be supported on both sides by that selection. Only the entries between the selected vectors have to be measurable and polynomially bounded in the relative parameter.

`TestBlocks.presentation` gives the compressed weights a `BlockBasis`. `bounds` applies the operator growth and trace measurability estimates for this presentation, the Casimir iteration and the compact sampling estimate under `FiniteProfiles`. The same weight is used throughout the iteration. Finally `integrable` uses the outside moment bound on the relative axis and the trace identity to prove integrability of the original split term, including the discrete coefficient. The finite selection, coefficient estimates, Casimir action, compact model and height pairing remain hypotheses.
