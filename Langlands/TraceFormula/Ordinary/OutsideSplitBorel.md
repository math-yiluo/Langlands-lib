# Upper triangular coordinates and the Iwasawa chart of SL₂

Let \(G=\mathrm{SL}_2(\mathbb A_F)\) for a number field \(F\), and
let \(M\) be the adelic one-dimensional split torus with diagonal map
\(i\) from `OutsideSplitDiagonal`. Write \(B\) for the upper triangular
locus in \(G\) and \(U\) for the subgroup of upper unitriangular matrices.
These are `Upper.borel` and `Upper.radical`.

Continuity of the matrix entries gives closedness of both loci. In
`radical` it suffices to impose \(g_{21}=0\) and \(g_{11}=1\), since
the determinant equation forces \(g_{22}=1\). The multiplication and
inverse formulas give the subgroup laws, and the diagonal matrix formula
gives normalization by \(i(M)\).

The homeomorphism `coordinates` sends \((m,u)\) to \(i(m)u\) in \(B\).
For \(g\in B\) the diagonal entries satisfy \(g_{11}g_{22}=1\).
Thus they define a unit of the adèle ring together with its inverse.
Both entries vary continuously, so this defines a continuous map into
the idèles with their units topology. Convert this unit into the torus
point \(p(g)\) using `adelicCoordinate` in reverse. The inverse to
multiplication is
\[
   g\longmapsto \bigl(p(g),\,i(p(g))^{-1}g\bigr).
\]
This also proves that the multiplication map into \(G\) is a closed
embedding.

`upperInclusion_mem` transports vanishing of the lower left entry from
the algebraic upper Borel to affine adelic points via the matrix
comparison for \(\mathrm{GL}_2\). Consequently, if the image of this
parabolic times \(K\) covers \(G\), the coordinates above refine each
such factorization to \(g=i(m)uk\). This gives `chart`.

For `TestCompacts` with maximal compact at infinity,
`iwasawaWithInfiniteCompact` applied to the upper Borel supplies an
adelic maximal compact with the prescribed infinite factor. The factor
criterion for membership in an adelic maximal compact puts every
infinite projection in the test compact. `testChart` chooses a chart
with this property, the diagonal map \(i\), and subgroup \(U\).
