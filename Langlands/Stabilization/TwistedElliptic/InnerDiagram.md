# Central components and integral restriction at a rational elliptic point

Let \(p\) be a rational elliptic point with a torus resolution \(R\) of
its stable centralizer \(I\). Assume `InnerTorusAlignment` with the marked
elliptic torus of an endoscopic datum. Let \(P\) be the matrix pairing and
assume `NormMark`, reductivity of the ambient matrix model, the diagonal
Cartan condition for the endoscopic group and `MarkedCharacters.Extends`
for the marked ambient torus.

`MatrixPairing.NormMark.innerBoundary` gives an additive isomorphism

\[
 X^*(I)_F / \operatorname{im}\bigl(X^*(G)_F{}_{\theta}\to X^*(I)_F\bigr)
 \simeq \ker(\texttt{CentralDifference.projection}\ U).
\]

Here the characters are rational over the base field, the subscript
\(\theta\) denotes coinvariants and the projection acts on component
groups. This is an integral comparison, including torsion. It uses no
measure data. Apply `formRestrictionOfKernels` with the character
isomorphism and restriction identity from `InnerTorus`, then apply
`torusPeriods` to construct the period diagram. The boundary is injective
by `TorusPeriods.boundary_injective` and its range is precisely this
kernel by `TorusPeriods.exactness`.

The degree-one comparison is obtained from `innerSquare`. As in
`PairTateAligned`, transport the ambient and relative Galois lattice
presentations along the isomorphisms of the tori. The inverse quotient
square and `relativePresentation_v` give compatibility with the central
difference. Ellipticity supplies the vanishing of the invariant kernel
used by `EndoscopicTorus.Elliptic.latticeSquare`. Its comparison identifies
the projection image with `R.DegreeOneCokernel` as types.

`innerIndices` uses the same resolution in both constructions. It combines
them with the split periods via `restrictionIndicesOfPeriods`, using
`splitCentreStatement` and assuming `SplitMeasureStatement`, a system
of elliptic measures and `SplitRegular`. `hasDiagram_of_innerAlignment`
packages the result for `MatrixPairing.comparisonWitness`. Neither the
existence of aligned tori on the inner form nor that of a matrix pairing
is deduced here.
