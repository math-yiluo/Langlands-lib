# Twisted Frobenius actions and matching outside factors

This module derives a local linear algebra criterion for
`Satake.MatchesAt` in `OutsideTransport`. The motivation is the adjoint
weight description of the partial factors in Arthur, *A stable trace
formula I. General expansions*, §3, (3.7).

Let \(A\) denote the action of a Frobenius lift on one adjoint weight
space. For residue cardinality \(q\), weight scale \(k\) and real root
coordinate \(t\), `Satake.twistedRoot` is \(q^{-ikt} A\).
`EulerBlock.factor_shift` uses the substitution formula for the Euler
polynomial of a scalar multiple. Splitting the exponential at \(z+ikt\)
and using `Satake.block_poly` gives `Satake.factor_twistedRoot`, the
identity

\[
 B(z+ikt,0) = \det(1-q^{-z}(q^{-ikt}A))^{-1}.
\]

The formula uses the same total inverse convention as `EulerBlock.factor`.
`Satake.Intertwines` asks for representatives of two classes at the place
and a complex linear equivalence commuting with the twisted actions.
The equivalence conjugates one operator to the other, so their Euler
polynomials coincide. The two factors are therefore equal for all \(z\).
Applying this argument at each corresponding pair of roots and each
place outside \(V\), with equality of scales, yields
`Satake.matchesAt_of_intertwines`.
