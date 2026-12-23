# From the projected operator sum to the invariant expansion

Arthur, *A stable trace formula I. General expansions and asymptotic
formulae*, §3, pp. 46–50, Proposition 3.3 and (3.13)–(3.16), derives
an invariant expansion by splitting the operator in the projected
noninvariant sum, regrouping the integrals, and using induction on
the Levi subgroups. This module proves that implication with the
comparison and analytic inputs specified below.

## Hypotheses for a test

`IntertwiningComparison D W f` concerns the test $f$ at a fixed Levi $N$.
It takes induced operator models for the global classes of each $M\le N$
in the central discrete support at the fixed radius. It requires

* the pairing with heights and the product normalization of the axes,
* almost everywhere vanishing of the action for ramified classes and
  the finite operator splitting of p. 48 for spherical classes,
* the differentiation and weight estimates of `DerivativeBounds` and,
  for each chain $M\le K\le N$, either finite support of the action on
  spherical labels or summability of the outside moment majorants,
* agreement of the fibre integral of the local trace with the weighted
  character almost everywhere,
* countability of the spherical labels, the generic Weyl transport
  `Regular`, and strong measurability of the weighted integrand on $K$.

The models may depend on the test, so they can be taken at its level.
The module does not construct these models or prove these hypotheses
for the automorphic spectrum.

## Integral and sum identities

`globalSum` uses the discrete coefficients, global weighted traces and
relative axes of (3.14). Write $B_{M,K}$ for `pairIntegral`, the integral
of $a^K J_K$ for the part of the measure on $K$ induced from $M$, with
both Weyl weights omitted. It vanishes unless $M\le K\le N$.

`branch` combines the derivative estimate, Fubini and the fibre
comparison to give integrability of the separate spherical terms. The
support alternative gives summability of their absolute integrals.
The coefficient calculation on generic branches now applies without
pointwise estimates at exceptional parameters. `hasSum_pair` sums these
terms to $B_{M,K}$. `hasSum_global` sums the global integral terms for
$M$ to $\sum_K B_{M,K}$ by the finite operator splitting and omission of
ramified classes. Thus the unweighted sum over global labels at each
$M$ is a convergent sum in $\mathbb C$.

`integrable` gives absolute integrability against the full measure for
$K$. In `intermediate`, (3.11) expresses this integral as
$\sum_M w(K,M)B_{M,K}$ with $w(K,M)=|W_0^M|/|W_0^K|$.
`weighted` applies $w(N,K)w(K,M)=w(N,M)$ and interchanges two finite
Levi sums to obtain the right hand side of (3.15) from `globalSum`.

## Descent and the unitary term

With the comparison data for all Levi tests, `absolute` applies the
integrability part of spectral descent to the invariant characters.
`invariant` additionally assumes that the projected distribution
`JAt` agrees with `globalSum` on those tests, the input (3.14). It
then derives (3.13) using the same descent and the weighted formula.
`invariant_split` separates the term (3.16). Given the discrete
compression estimates and identification of the diagonal traces on
the same projected test, uniqueness of the sum identifies $B_{G,G}$
with `discreteAt`. The remaining terms of (3.16) are the proper
inductions $w(G,M)B_{M,G}$, distinct from the proper invariant
weighted terms in (3.13).
