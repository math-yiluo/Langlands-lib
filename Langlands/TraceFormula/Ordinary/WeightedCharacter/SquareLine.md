# Unitary normalization on lines for square-integrable inducing data

`SquareLineStatement` applies the analytic conclusion of `StandardLine`
to opposite compact standard integrals. It concerns a connected reductive
affine group scheme locally of finite type over a nonarchimedean local
field. Let the cocharacter \(\chi\) specify a parabolic \(P\), its opposite
\(\bar P\), and their common Levi. The `OppositeCompact` hypothesis gives a
compact open subgroup \(K\) with both Iwasawa decompositions, such that the
Levi projections of \(K\cap P\) and \(K\cap\bar P\) land in \(K\).

The inducing smooth complex representation \(A\) has a `LeviNormalization`.
It is irreducible and square integrable modulo the indicated split center,
with the specified inversion-invariant Haar measure on the quotient.
There exist an invariant positive form on \(A\) and `OppositeScalarData`.
These data consist of rational continuations of both standard integrals,
nonempty open subsets of their full convergence domains, and a nonempty
open irreducibility locus for the induction from \(P\). The integrals use
the quotient measures of `DynamicOppositeStandardIntertwining` at the
fixed source normalization determined by \(K\).

For **every** such choice of form and data, `OppositeCompact.Normalizable`
gives a fraction \(n/d=j_P^{-1}\) in the unramified function field. Here
\(j_P\) is `OppositeScalarData.scalar`, the canonical scalar of the
composition starting at \(P\). The denominator is nonzero on the unitary
torus. There is one dense subset \(B\) of this torus with the following
property. Let \(\tau\) map the complex plane to the unramified characters
with entire evaluations, and suppose \(\tau(it)\) is unitary for all real
\(t\) and lies in \(B\) for at least one such \(t\). The set of such hits is
dense in the real line. There both operators are regular and, after
scalar division in the two directions, are mutually inverse isometries of
the compact pictures. The isometries have extensions with real analytic
columns in each direction along the entire axis. The factors satisfy
`HasPolarOperators` for \((n/d)\circ\tau\), including the local reciprocal
product identity wherever this scalar is nonzero on the axis. The factors
may depend on the line.

The source for the scalar and compact pairing is Waldspurger, *La formule
de Plancherel pour les groupes p-adiques* (2003), IV.3, pp. 285 and 287,
especially (6). The derived assertion takes the unitary normalization
properties of Arthur, *Intertwining operators and residues I. Weighted
characters* (1989), §2, Theorem 2.1, pp. 28–29, in the linewise setting
used to compare opposite factors in *Canonical normalization of weighted
characters and a transfer conjecture* (1998), §2, pp. 5–8. It asserts no
compatibility among different parabolic pairs or different Haar scales.
