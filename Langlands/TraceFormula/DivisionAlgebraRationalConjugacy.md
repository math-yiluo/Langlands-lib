# Matching rational conjugacy by characteristic polynomials

The reduced characteristic polynomial is invariant under conjugation by a
division-algebra unit. The proof maps the polynomial into the Library's finite
Galois matrix chart and uses invariance of the usual characteristic polynomial
under matrix conjugation.

When two units have the same separable reduced characteristic polynomial
\(P\), the polynomial is irreducible by
`irreducible_reducedCharpoly_of_separable`. The units are roots of \(P\),
so they define embeddings of \(F[X]/(P)\) into the division algebra.
`fieldEmbeddingsConjugate` conjugates the embeddings by an actual unit, and
evaluation on the class of \(X\) conjugates the given units.

For matrices with the same separable characteristic polynomial, the two
cyclic bases give a rational conjugating matrix through
`regularCyclicBasis` and `cyclicBasis_conjugator`.
`finiteAlgebraRationalUnitEquiv` packages `finiteAlgebraRationalUnit`
as the existing composition of the affine coefficient equivalence
with the left tensor unit isomorphism.
