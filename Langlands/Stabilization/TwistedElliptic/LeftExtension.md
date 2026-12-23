# Adding a term in degree −2

This is the cochain calculation behind the exact sequence in Labesse,
*Stable twisted trace formula: elliptic terms* (2004), §IV.3, p. 517.
It uses `CoeffComplex.H0` and the map `fromH1` of `GeometricCharacter`.

Let \(D=[1\to B\xrightarrow{g} C]\). The condition `ha` makes the
first group trivial without fixing a particular model of the trivial
group. Given a discrete coefficient group \(U\) and an equivariant
homomorphism \(j:U\to B\) with \(gj=1\) in multiplicative notation,
`prepend` makes the complex \(E=[U\xrightarrow{j} B\to C]\).
`inclusion` gives the natural map from \(D\) to \(E\).

`inclusion_exact` proves exactness at the middle term of

\[
  H^1(\Gamma,U)\longrightarrow \mathbb H^0(\Gamma,D)
  \longrightarrow \mathbb H^0(\Gamma,E).
\]

A locally constant cocycle \(u\) maps in the last complex to the
boundary of \((u,1)\). Conversely, if an image is the boundary of
\((u,v)\), then its first coordinate gives \(\partial u=1\). Dividing
the original representative by \((1,j(u),1)\) leaves the boundary of
\((1,v)\) in \(D\).

`VanishesTwo` means that every locally constant two-cocycle is the
coboundary of a locally constant one-cochain. Under this condition
and continuity of the actions for discrete coefficients,
`inclusion_surjective` gives surjectivity onto \(\mathbb H^0(\Gamma,E)\).
Indeed one can divide a representative by the boundary of \((u,1)\)
with \(\partial u\) equal to its first coordinate. The remaining two
coordinates then give a cycle for \(D\).

`descendCharacter` handles the topology separately. For a surjection
\(f:A\to B\) and maps from a common topological space \(X\) with
\(b=f\circ a\), let a circle character of \(A\) kill the kernel and
be continuous on composition with \(a\). The quotient by the kernel
gives a unique character of \(B\). Its pullback along \(b\) is continuous,
so the topology induced by the character is a group topology making
\(b\) continuous. This proves continuity for the coinduced group
topology on \(B\).
