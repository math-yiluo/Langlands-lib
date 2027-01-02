# Rational normalizing factors on the unit circle

Arthur, *Intertwining operators and residues I*, §4, pp. 38–39, describes
rank-one normalizing factors at a finite place as rational functions of a
multiplicative parameter. On an imaginary line the variable takes the form
`circleTwist c v` $=\exp(icv)$, where the frequency incorporates the logarithm
of the residue cardinality. A fixed complex scale can be included in the
rational function. This is the finite-place counterpart of the gamma-factor
estimates in `ScalarPhase`, for use with the normalization comparison after
(3.14) of *A stable trace formula I. General expansions*, §3, pp. 47–48.

`circleFactor r c` evaluates the reduced numerator and denominator and takes
their quotient, using totalized division. `ScalarPhase.circle` proves the
phase estimate for any measurable center coordinate, every real frequency
and every such rational function. The phase representative has modulus one
even at singular parameters. It agrees with the conjugate quotient wherever
the evaluated factor is nonzero. No assertion of regularity at a pole is
needed for this statement.

For a linear factor $z-b$ on the unit circle, conjugation sends $z$ to $1/z$.
If $|b|\ne1$, the phase is
$$\frac{1-\bar b z}{z(z-b)}.$$
If $|b|=1$, cancellation gives $-\bar b/z$ away from $b$, and this last
formula extends across $b$. Both resulting denominators are nonzero on the
whole circle, so `RayControl.multiplicative` gives the estimates through
every center. The polynomial case follows by splitting over the complex
numbers and multiplying over the multiset of roots with the leading
coefficient included. The quotient law for `ScalarPhase` gives the result.
