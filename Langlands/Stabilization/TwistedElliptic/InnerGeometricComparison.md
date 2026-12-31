# Comparing the ambient groups over a common field

Let $B,H$ be groups over $F$, and let $e:B_{\overline F}\simeq
H_{\overline F}$. Suppose $E$ contains both $\overline F$ and the
intermediate field $V$ compatibly over $F$. Given $z\in H(E)$,
`GeometricTransport.comparisonIso` is the isomorphism
\[
 (B_V)_E \longrightarrow H_E
\]
obtained by comparing the tower pullbacks, extending $e$ to $E$, and
applying the inner automorphism of $z$. The intermediate field on the
source allows a closed subgroup of the source to descend inside $B_V$.

The projection of points along `towerBaseChangeIso` agrees with two
successive projections, as follows by comparing the first projections of
the scheme pullbacks. Hence the extended isomorphism acts by `transport`
on coefficient points, using naturality of `Lie.affineBaseChangeEquiv`
with respect to group homomorphisms. The formula for an inner automorphism
on points and the constant point comparison then give
`comparisonIso_apply`. On an $E$-algebra $A$ this formula is conjugation
of the transported point by the image of $z$ in $H(A)$. In particular it
applies to dual numbers. `comparisonIso_rational` gives the corresponding
identity for rational points over $E$ via `baseChangeCoeffEquiv`, which
uses the same pullback projection.
