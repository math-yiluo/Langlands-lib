# Left compact-finite convolution on the discrete spectrum

For a smooth compact test \(f\), `adjointCompactTest` is
\(f^*(g)=\overline{f(g^{-1})}\) and `squareCompactTest` is \(f*f^*\)
with respect to adelic Haar measure. If \(R\) denotes the integrated
action of \(f\) on the canonical quotient, the two kernels act by
\(R^*\) and \(RR^*\) respectively. The proof uses adelic unimodularity
for inversion and `integratedActionConvolution` for the product.

`LeftCompactFinite.compact` proves compactness of the compressed action
on the discrete spectrum when the left translates by the infinite compact
subgroup span a finite-dimensional space. It uses the maximal split torus,
generic cocharacter, Iwasawa and positive torus compatibility hypotheses,
positive matrix size and norm-one Lie atlas of
`finite_of_reproducedFiniteVectors`.

Decompose the discrete spectrum as a closed orthogonal sum of irreducible
subrepresentations. Both \(R\) and \(R^*\) preserve them. On each summand,
`LeftCompactFinite.finiteImage` puts the image of \(R\) into a
finite-dimensional space of compact-finite vectors. For each summand on
which the norm exceeds \(\delta>0\), `exists_reproduced_of_largeBlock`
supplies a unit vector in this space reproduced by \(cRR^*\) with
\(|c|\leq\delta^{-2}\). These vectors are orthonormal, and the square
kernel is common to all of them. The reproduced family is therefore
finite. Now `compact_of_finite_largeBlocks` gives compactness into the
ambient space, which persists after orthogonal projection.
