# Absolute integration from comparisons on generic branches

Arthur, *A stable trace formula I. General expansions and asymptotic
formulae*, §3, pp. 45–46 and 49, uses generic irreducibility and the
coefficient identity in general position to regroup the terms of
(3.14) according to (3.11). The following criterion works separately
for each inducing group in that measure. In particular it allows the
character calculation to have an exceptional null set for each discrete
local class.

Fix $M\le N$. Let $g$ be strongly measurable on the unitary classes for
$N$ and let $u_\sigma$ be integrable functions of the relative twist for
the countably many spherical labels of $M$. `BranchComparison` asks that
on the branch of a discrete local class $\rho$, the value of $g$ agree
almost everywhere with $\sum_{\sigma\mapsto\rho}u_\sigma$. It also
requires $\sum_\sigma\int |u_\sigma|<\infty$.

For $\nu$ the measure `P.induced h` before multiplication by the Weyl
factor, `integrable`, `hasSum` and `integral_norm_le` then give
$$
 g\in L^1(\nu),\qquad
 \sum_\sigma \int u_\sigma=\int g\,d\nu,\qquad
 \int |g|\,d\nu\le\sum_\sigma\int |u_\sigma|.
$$
The proof reindexes the majorant by the local classes and their fibres.
On each fibre, absolute convergence permits termwise integration.
The triangle inequality and Tonelli bound the integral of the norm of
the sum. Summing these bounds gives integrability for the countable
sum of branch measures. The proof uses generic irreducibility to
identify the constituent sum with branch evaluation almost everywhere.

`OutsideData.branchComparison` applies this argument to the product of
`spectralCoefficient` and a character function. `branchTerm` uses one
global label, its outside factor and the character on its local branch.
The comparison follows from `coefficient_regular` under the almost
everywhere Weyl transport hypothesis. Integrability of the separate
products and summability of their absolute integrals suffice here,
without any bound on the choice of branch at reducibility points.
