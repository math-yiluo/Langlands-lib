# Convergence and integrated linearity for fixed truncation data

`Adelic.FixedConvergenceStatement` states a version of the geometric
bound in which the choices used to define heights and cutoffs are given.
This lets the identity action and a twisted action use the same heights.

Let $G$ be connected reductive over a number field $F$. Fix a maximal
split torus, a generic cocharacter and relative reflection data. Let
$\theta$ preserve the resulting minimal pair, with a based action $b$
transporting standard subgroups. Fix an Iwasawa compact $K$ for the
minimal parabolic and the bijective restriction to the torus used for
the height. Assume `IsSiegelCovering` with compact factors having
compact subgroup $K$ and parameter $T_1$, and
`IsRelativeSiegelPartition` for these heights and reflection data.
The formulation uses the automorphism directly and makes no separate
assumption on its action on the split centre.

Write $A=G(\mathbb A_F)$, $Z=\mathfrak A_G$ and $X=ZG(F)\backslash A$.
For each compact $\Omega\subset A$ there are a real number $c$ and
a finite set $S$ of coarse classes in `Classes θ`. They work for
all continuous circle characters $\omega$ trivial on $G(F)$ and $Z$,
all adelic tests $f$ supported in $\Omega$, and all parameters $p$
with $\alpha(p)\ge c$ for every simple relative root $\alpha$.

For $s=A$ or $s=\mathfrak o$ a coarse class, let $k_s^p(f)$ denote
`Adelic.quotientDiagonal` and put
$$
J_s^p(f)=\int_X k_s^p(f)(x)\,dx
$$
with `RestrictionSplitCentre.canonicalMeasure`. The assertion gives
measurability and integrability, and identifies the pullback at every
point with `Adelic.diagonal`. For any other adelic test $g$ supported
in $\Omega$ and any $a\in\mathbb C$ it includes the identity
$$
J_s^p(af+g)=aJ_s^p(f)+J_s^p(g).
$$
The class diagonals vanish outside $S$ and sum pointwise to $k_A^p(f)$.
The integrated conclusions are
$$
\sum_{\mathfrak o}\int_X |k_{\mathfrak o}^p(f)(x)|\,dx < \infty,
\qquad
\sum_{\mathfrak o} J_{\mathfrak o}^p(f)
=J_A^p(f)=\sum_{\mathfrak o\in S}J_{\mathfrak o}^p(f).
$$

## Origin

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`.
See lines 9217–9220 for the central average, 9444–9456 and 9513–9519
for the kernels and modified diagonal, 9567–9586 for the class
decomposition and 9864–9921 for Theorem 9.1.2 and its proof.
The fixed choices and explicit Siegel hypotheses isolate the analytic
part of `Adelic.AbsoluteConvergenceStatement`. Integrated linearity is
a derived assertion from linearity of the central average, the
convergent kernel sums, radical integration and quotient integration.
There is no claim of polynomial dependence on $p$ here.
