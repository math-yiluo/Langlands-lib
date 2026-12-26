# Character indices and the change of logarithmic coordinates

`Langlands.Stabilization.TwistedElliptic.CharacterCoordinates` gives
additive identifications of \(X\) with \(\mathbb Z^n\) and \(Y\) with
\(\mathbb Z^n\times T\). In the intended application \(X\) is the
character group of a connected endoscopic group, \(Y\) that of a stable
centralizer and \(T\) its finite character torsion. The purpose is to
relate the character index used after (6.4.14) of Kottwitz and Shelstad,
*Foundations of twisted endoscopy*, pp. 100–101, to the volume of a
logarithmic box as in `TwistedElliptic.IsSplitHaar`.

For an additive homomorphism \(f:X\to Y\), write \(p:Y\to\mathbb Z^n\)
for `freePart` and \(M\) for `freeMap`, the matrix of \(pf\) in the
specified coordinates. `onLogs` is the real linear map given by the
transpose of \(M\). `det_onLogs` computes its determinant by transposition
and change of scalars.

Suppose \(T\) is finite. Every real additive functional \(\ell\) on
\(Y\) vanishes on \(T\), as multiplication by \(|T|\) kills that
summand. By expansion in the standard basis, `onLogs_eval` proves
\[
 M^{\mathsf t}\bigl(\ell(e_i,0)\bigr)_i
   =\bigl(\ell(f(e_j))\bigr)_j,
\]
where the coordinate identifications are implicit. If \(f\) is injective,
so is \(M\). Indeed, an element in the kernel maps into \(T\), so
multiplying by \(|T|\) kills the original element by injectivity. The
source is torsion free. Hence the real determinant is nonzero.

`index_eq` assumes injectivity of \(M\) directly. Apply
`restriction_indices` to \(f,p\). The projection is surjective with
kernel in bijection with \(T\), giving
\[
 [Y:fX]=[\mathbb Z^n:M\mathbb Z^n] |T|
       = |\det M^{\mathsf t}|\,|T|.
\]
The second equality uses the determinant of the integral isomorphism onto
the image. The result is stated in the reals. It also holds with the
zero-cardinality convention for infinite \(T\). In the finite case this
shows why torsion contributes to the index even though real logarithms
annihilate it.
