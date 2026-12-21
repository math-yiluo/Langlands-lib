# Comparing normalizations at a regular base point

`RegularNormalizationStatement` concerns the chamber sums in J. Arthur,
*Canonical normalization of weighted characters and a transfer conjecture*
(1998), §2, pp. 5–7, in particular the comparison of the two limits in
the proof of Lemma 2.1. It also treats the paired half shifts used in
the comparison following (6.4) of *A stable trace formula III* (2003),
pp. 74–76. For the contragredient convention see *On elliptic tempered
characters* (1993), §4, pp. 99 and 102, (4.3) and (4.7).

Fix an imaginary base parameter, absorbed into the functions below.
For a rank-one factor \(h\) put \([h] (t)=h(0)^{-1}h(t)\).
For each root in a finite subset \(A\) of the root set, `RegularFactors`
requires \(f,g\) analytic in the real coordinate \(t\) at zero and
nonzero there, and \(\mu=(fg)^{-1}\) in a neighborhood of zero. The two
opposite factors are expressed in the same coordinate. In the application
\(A\) takes one root of each pair of reduced roots, oriented positively
for \(\bar P\). Thus \(\alpha\in A\cap S\) singles out the roots whose
sign in the chamber \(S\) differs from that in \(P\). The coordinate in
Lean is \(t=\Lambda(\operatorname{restrictedRoot}(a,\alpha))\).
Any scale relating this vector to the coroot is absorbed into the
one-variable functions, including the sign for the opposite factor.

Let \(c\) be the germ of a smooth family, as for a raw intertwining
family after pairing with a test operator and taking traces.
`rNormalize` multiplies \(c_S\) by the product of \([f] (t)^{-1}\)
over \(A\cap S\). `muNormalize` uses \([\mu] (t/2)\) instead.
`oppositeShift` is the product over all of \(A\) of \([f] (t/2)\)
for \(\alpha\in S\) and \([g] (t/2)\) otherwise. It corresponds to the
half shift of \(r_{Q\mid\bar Q}\). All three constructions give smooth
family germs.

The statement identifies three weighted limits at zero. These are the
limit of `muNormalize`, that of `rNormalize` multiplied by `oppositeShift`,
and that of `quotientNormalize`. The last family multiplies `rNormalize`
by the product of \([f] (t/2)/[g] (t/2)\) over \(A\cap S\). The omitted
factor \(\prod_{\alpha\in A}[g_\alpha] (t_\alpha/2)\) is common to the
chambers and tends to one. This formulation isolates the quotient
appearing in the continuation argument of Proposition 2.3.

For a second smooth germ \(d\), the weighted limit of \(cd\) is preserved
by applying `muNormalize` to \(c\) and `dualMuNormalize` to \(d\).
The latter uses \([\mu] (-t/2)\) with the same rank-one function.
The two families use one common displacement. This assertion presupposes
the identification of the rank-one functions and root indices on the two
copies. It concerns scalar chamber germs at regular base points and
does not supply the intertwining operators, the trace realization or the
continuation to singular parameters.
