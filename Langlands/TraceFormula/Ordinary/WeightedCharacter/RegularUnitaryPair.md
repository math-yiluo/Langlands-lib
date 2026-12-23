# Removing poles from a generic unitary pair

`RegularUnitaryPairStatement` is a derived criterion motivated by
Arthur, *Intertwining operators and residues I. Weighted characters*
(1989), §2, Theorem 2.1, pp. 28–29, in particular (R2), (R3), (R4)
and the nonarchimedean part of (R6). For normalized intertwining
operators the two directions correspond to interchanging the source
and target parabolics. The criterion addresses extension from generic
unitary parameters. It takes the generic isometric equivalence and
the denominator factorizations as hypotheses.

Let \(M\) be a connected reductive group over a nonarchimedean local
field. Write \(X\) for the group of unramified characters defined by
the absolute values of rational characters on \(M(F)\), and \(X_u\)
for its unitary subgroup. Use the rational point topology.
Let \(A(z):V\to W\) be complex linear isometric equivalences between
normed spaces on a dense subset \(D\subset X_u\). Completeness of
the spaces is unnecessary.

`OperatorQuotient` along \(\chi:Y\to X\) means that a single regular
function \(b\) on \(X\) satisfies a prescribed predicate and is
nonzero on \(\chi(Y)\), and that a polynomial operator \(N\) on
\(X\) satisfies \(N(\chi(y))=b(\chi(y))A(y)\). Polynomiality means
that each column is a finite sum of fixed vectors with regular
coefficients. The denominator works for all columns.

Assume such presentations for \(A\) and its inverse along \(D\hookrightarrow X\).
Each denominator must admit a `RationalUnitaryPoleFactorization`, a
product of powers of differences of lattice basis coordinates from
unitary constants, times a regular function nowhere zero on \(X_u\).
The factorizations may differ between the two directions.

Then there is a unique extension of \(A\) to linear isometric
equivalences on all of \(X_u\) with strongly continuous forward and
inverse maps and polynomial operator fractions in both directions
along \(X_u\hookrightarrow X\). In particular the new denominators
are nonzero everywhere on \(X_u\).
