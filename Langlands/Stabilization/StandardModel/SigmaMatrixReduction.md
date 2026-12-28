# Remaining inputs for the two expansions

`SigmaMatrixReduction.reduce` is a conditional reduction of
`SigmaStatement`. It uses `MaximalTorus.exists_weyl` and the connected
centralizer theorem of `CentralizerReductive`. The recursive constants
follow the connected case of Arthur, *Unipotent Automorphic
Representations: Global Motivation*, §8, Theorem 8.1 and Lemma 8.2.

`ConnectedReps` asks for finite elliptic transversals only in connected
reductive groups with finite centre. This suffices to define the choices
for the recursion since `TorusRank` supplies the full Weyl fibres. For a
connected group with infinite centre, `InfiniteCenter.not_elliptic`
excludes every elliptic element using torus conjugacy and the full
Weyl fibres. The empty set is then a transversal. In disconnected groups
with non-toral identity component, the proposed comparison for one
enumeration in each component already supplies a transversal.

These steps give `SigmaReductions.EnumerationInput`. Applying
`CentralizerReductive.reduce` also requires conjugacy of maximal tori,
the comparison in the toral case, existence of matrix realizations of
central quotients and the stated disconnected comparison for the
recursively defined constants. The theorem leaves these hypotheses
and `ConnectedReps` explicit.
