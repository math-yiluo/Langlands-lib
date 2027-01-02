# Two traces for the diagonal torus of split SL₂

In J. Arthur, *A stable trace formula I. General expansions* (2002), §3,
pp. 42–45 and 47–49, the outside ratios of (3.7)–(3.8) and Lemma 3.2
enter the splitting after (3.14). This module evaluates the two Levi
summands for the diagonal torus, before the outer Weyl factor and the
regrouping of (3.15). The calculation uses the mixed limit of
`OutsideSplitMixedAt` with its supplied chamber operators. It does not
construct global intertwining operators or identify them with those data.

Fix a number field, the discrete torus component `D`, a radius $t$, a
norm-one test $f$ and an ambient Haar measure. Let $A_p(x)$ be the test
action on `discreteSections` for $p\in D.\mathrm{support}(t)$ at real
twist $x$. Write $a_p$ for its discrete coefficient. Both terms use the
same additive Haar measure on the full twist line $X$. In Riesz
coordinates this is `axis ⊓ ⊥ᗮ`. We assume the maximal compact conditions
on the ambient and torus test data and a cocharacter basis for the torus
frame. A class is visible if some $A_p(x)$ is nonzero.

`HasAxisRaysAt` asks for a `SectionRays` comparison in direction space
`axis` for each visible class, with a conull retained set for that class.
For `mixedAtPairing_two_terms` the visible characters must also be
unramified outside $V$. Write $r_p^G(x)$ for `radiusWeight D t V ⊥ p x`
and $W_p(x)$ for `chamberAtWeight` at `axis`, built from the chamber
entries on the test block. The theorem gives the mixed pairing as

$$
\sum_p\int_X a_p r_p^G(x)\operatorname{tr}(A_p(x))\,d\nu(x)
+\sum_p\int_X a_p\operatorname{tr}(W_p(x) A_p(x))\,d\nu(x).
$$

The two Levi spaces are $0$ and the whole line. The comparison on $0$
comes from `ForwardRays.atBot`, retaining exactly the same twists.
The roots have common kernel $0$. On the retained set,
`ForwardRays.trace_central` therefore identifies the first weighted
trace with the ordinary trace, using trace class and both projection
identities for $A_p(x)$. At `axis`, `outsideAt_eq_normalizing` and
`normalizing_self` give scalar one on visible classes. The proof applies
`mixedAtPairing_split`, reduces the class sums to the finite visible set
and uses equality almost everywhere in each ordinary integral.

`traceAtPairing` allows any scalar density. Its identity weight has
constant matrix entries by orthonormality. Thus `traceAt_absolute`
follows from `weightedAt_absolute` for densities satisfying
`AnalyticEstimate` class by class. This includes $r_p^G$ by
`outsideAt_estimate`. For $V\subseteq S$, `traceAtPairing_split` applies
`weightedAtPairing_split` to the identity, giving the double Levi sum of
`changeWeight` densities, each covered by `changeTerm_estimate`. This
change of places requires no chamber comparison.

For `chamberAt_absolute`, choose an auxiliary finite set containing the
ramification of every visible character by `exists_visible_level`.
The `axis` piece then has scalar one on the visible classes and both
integrands vanish elsewhere. `mixedAtPiece_absolute` applies, so the
conclusion needs no choice of level. Each absolute convergence theorem
gives integrability class by class, summability of the integrals of norms,
integrability of the sum and the exchange of sum and integral.
