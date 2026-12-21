# Ordinary data for the normalized discrete expansion

`Langlands.TraceFormula.Ordinary.ordinaryDatum hG e` specializes
`TwistedDiscrete.NormalizedDiscrete.Datum` to an ordinary connected reductive
group over a number field. It takes a continuous real linear equivalence
$e$ from `RealCharacterDual F G` to a finite-dimensional real inner product
space $A$. Both the fixed height space and the full height space are then
identified with $A$. The projection is $e$ and the embedding is its inverse.

The group and height automorphisms are identities. The base point is $1$,
the two auxiliary characters are trivial and the operator on the canonical
quotient is the identity isometry. These choices give the covariance by
conjugation by $1$. `ordinaryDatum.action` proves that the action is precisely
`canonicalL2RightAction` on $L^2$ for `canonicalMeasure F G`. The auxiliary
characters here have a different role from any automorphic character used
to project a test along a central torus. The construction itself performs no
such projection.

`height` identifies the height of $g$ with $e(H_G(g))$, where $H_G$ is
`characterLog F G`. The equivalence is injective, so `height_eq_zero_iff`
and `ker_split` identify the zero fibre and the kernel of the height
homomorphism with `normOneSubgroup F G`.

By `TwistedDiscrete.centralDeterminant_one`, the central determinant is $1$.
The formulas `test_apply` and `splitTest_apply` follow by substitution in
`Datum.test_apply` and `Datum.splitTest`. With $z$ the positive central
section `Datum.lift` in these coordinates, they give

$$
 f_p(g)=\mathbf e(-\langle e(H_G(g)),p\rangle) f(g),\qquad
 f_{\mathrm{split}}(g,x)=f(gz(x)).
$$

Both zero specializations equal $f(g)$. This calculation fixes the
Fourier convention of `NormalizedDiscrete` and keeps the choice of height
coordinates visible. It makes no identification between a separately
chosen Haar measure on the norm-one group and the measure of a height slice.
