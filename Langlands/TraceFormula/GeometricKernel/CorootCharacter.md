# Triviality of characters on positive coroot directions

Let \(T\) be a split torus in \(G\) equipped with relative root reflection
data. For a real cocharacter \(X\), `cocharacterPoint` is the unique
positive torus point \(p(X)\) whose normalized character logarithm is
\(\chi\mapsto\langle\chi,X\rangle\). Existence and uniqueness follow from
`exists_characterLog_eq` and `eq_of_characterLog_eq`. Addition of real
cocharacters becomes multiplication of these points.

For \(X=r\alpha^\vee\), the reflection representative acts by inversion.
Indeed the integral action formula sends \(\chi\) to
\(\chi-\langle\chi,\alpha^\vee\rangle\alpha\). Pairing with \(X\)
negates the initial value because
\(\langle\alpha,\alpha^\vee\rangle=2\). Positivity and equality of
logarithms give `cocharacterPoint_reflection`.

Let \(\omega\) be any homomorphism from the adelic points of \(G\) to
a commutative group. Apply `map_mul_rational_basePointEquiv` to
\(p(X/2)\) and the reflection representative. Commutativity and
cancellation show that \(\omega\) takes equal values on the images of
\(p(X/2)\) and \(p(-X/2)\). Their product is one. Hence the value on
\(p(X)=p(X/2)^2\) is one. Induction on the real span of all the coroots,
keeping the assertion for every scalar multiple, proves
`character_cocharacterPoint`.

`character_relativeSplitAdelicPoint` uses the torus lift of the
relative split point and membership of `relativeSplitVector` in this
span. In particular `character_fixedShift` applies to the positive
translations used for the fixed orbit coordinates. No continuity or
triviality on rational points is needed.
