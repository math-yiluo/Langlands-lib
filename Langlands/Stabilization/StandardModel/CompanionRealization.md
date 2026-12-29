# Integrated operators for the companion traces

The two traces in Arthur, *The Endoscopic Classification of Representations*,
§5.2, (5.2.11)–(5.2.12), pp. 267–268, use the inducing action and its
normalized self-intertwiner. See also Mok, *Endoscopic Classification of
Representations of Quasi-Split Unitary Groups*, v5, §6.2, (6.2.10), p. 163.
`CompanionRealizationStatement` is an auxiliary analytic assertion for
forming those traces in the model of `CompanionAction`.

Let $D$ be the adelic Hecke data with trivial central subgroup $X$, and
let $\pi$ be a continuous representation of the adelic points by bounded
complex-linear operators on a Hilbert space $V$. For each open subgroup
$L\le K_f$, take the archimedean action on $V^L$ via `CompanionRealization.level`.
Assume that action is admissible for $K$ in the sense of
`Langlands.Archimedean.IsAdmissible`.

For any specified left Haar measure $M$ and symmetries $\sigma$, there is a
`CompanionRealization` on $V$. For every symmetric test its bounded operator
is trace class and satisfies the vectorwise Bochner integral formula

$$
 I(f)x=\int f(g)\pi(g)x\,dM(g).
$$

For each Hecke bound $b$ a single finite-dimensional subspace contains all
$I(f)x$ with `D.HasBound b f.val`. The finite level fixes the output, and
the bound on its archimedean coefficients allows the use of admissibility.
The condition on $X$ turns compact support modulo $X$ into compact support,
so the integral here uses the full group with no central quotient.

Given a commuting continuous linear involution $R$ on $V$,
`CompanionRealization.companion` uses $\pi$ and $R$ themselves. Thus
`levi` reads $\operatorname{tr} I(f)$ and `twisted` reads
$\operatorname{tr}(R I(f))$ with the same Haar normalization and no
additional scalar factor. Unitarity, when available, passes directly to
`TestAction.PreservesInner`. The result leaves identification of the
induction and the normalization of $R$ to the application.
