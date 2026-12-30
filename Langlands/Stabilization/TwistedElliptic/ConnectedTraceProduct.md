# Trace products and connected covolumes

`ConnectedTraceProductStatement` is a sufficient arithmetic input for
`InnerTamagawaDensityStatement`. It concerns one connected reductive group
at a time. The uniformity is with respect to its geometric character module.
`InnerTamagawaDensityReductionStatement` states the implication. Both are
internal statements derived from the normalizations in `ConnectedTamagawa`
and `SpecialTransport`.

## Local and global conditions

Fix a number field \(F\) and the geometric character module of a connected
reductive \(G/F\). `SameCharacters G A` means that an additive equivalence
between the two character groups over \(\bar F\) intertwines every Galois
action. Consider a connected reductive \(A\) with this property, a closed
inclusion \(a:A\to H\) into a connected reductive group, and a closed matrix
embedding \(\rho\) of \(H\). Write \(S=a(A(\mathbb A_F))\).

One family of real functions \(V_{p,d}(r)\) must work for every such \(A\),
inclusion and embedding. `LocalTraceMeasure` at \(p\) requires a nonsingular
chart to exist on the subgroup of \(S\) supported at \(p\). In every chart
\(c\) of parameter dimension \(d\) with nonsingular Gram matrix, it asks that
\[
  \lim_{r\downarrow 0}\frac{m_p(c(B_r))}{V_{p,d}(r)}
     = \sqrt{\|\det(\operatorname{tr}(X_iX_j))\|^{m_p^{\rm abs}}}.
\]
Here \(X_i\) are the chart tangents in the matrix representation and
\(m_p^{\rm abs}\) denotes the place multiplicity. `TraceMeasureAt` uses
one at a finite place and the infinite place multiplicity otherwise.
The functions are existentially quantified. No particular construction
of additive volume or convergence factors is prescribed. At the dimensions
in use the positive limit forces the denominator to be nonzero for all
sufficiently small positive radii.

`IsTraceProduct` requires a Haar measure on \(S\) with the specified push
into the ambient group. `BoxMeasures` expresses its real masses on finite
boxes as products of the one-place Haar masses and an outside Haar mass.
`BoxMeasures.UnitLimit` requires some compact identity neighborhood \(C\)
in the ambient group for which
\[
  m^{s}(C\cap\mathrm{outside}(S,s))\longrightarrow 1
\]
as finite sets of places increase by inclusion. Thus the absolute scale
is prescribed even though the finite box factorization alone allows an
arbitrary global Haar scalar.

## Arithmetic meaning and application

For every positive \(v\) satisfying `HasConnectedOrder hA v` the statement
asks for a Haar measure of strip covolume \(v\) whose pushforward has this
product presentation. This includes the substantive comparison between
the cohomological formula and the product normalization. The expected
parameter volume is an additive ball volume with the local convergence
factor, distributing any common global constant among finitely many
places. The character module determines the Artin factors. On a rational
tangent basis the nonzero trace Gram determinant belongs to \(F^\times\),
so the product of the square roots of its normalized absolute values is
one by the product formula. Changing the basis multiplies the determinant
by a square, which accounts for the local Jacobian. These observations
motivate the criterion. They do not prove the covolume formula.

In the reduction, inner descent makes pullback of geometric characters
Galois equivariant. The local functions therefore cancel for two charts
of equal dimension. A conjugate one-place map transports a chart without
changing the Gram determinant. This gives preservation at the places
outside the test. The outside scalar then persists on enlarging the
exceptional set, where the two compact neighborhoods eventually correspond.
Their unit limits determine the scalar. This explains why the criterion
can be used without assuming any equality of measures on special spaces.
