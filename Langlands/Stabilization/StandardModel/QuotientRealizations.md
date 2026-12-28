# Realizing the barred groups as matrix groups

`QuotientComponents.realizations` proves `CentralQuotientRealizations`,
the simultaneous existence of the barred matrix groups in the sigma
identities of Arthur, *Unipotent Automorphic Representations: Global
Motivation*, §8. The proof constructs a realization for each algebraic
central subgroup of a reductive complex matrix group.

`CosetSeparation.chart` and `CosetSeparation.equations` give a finite set
of invariant equations for the prescribed subgroup. Take the representation
on the span of their right translates. `TranslationRepresentation.matrix`
and `kernel` verify regularity and the exact kernel. Use the range as the
target. `Algebraic.range` gives its algebraicity, and restriction of the
codomain gives the required surjection. `QuotientComponents.reductive` and
`image` give reductivity and the equality on identity components.

`QuotientComponents.reduce` supplies this construction to the connected
transversal reduction. The resulting implication to `SigmaStatement` still
assumes the torus comparison and the disconnected identities for the
specified recursive constants.
