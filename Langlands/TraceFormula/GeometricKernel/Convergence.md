# Absolute convergence of the modified geometric diagonal

`Adelic.AbsoluteConvergenceStatement` formulates the geometric bound
of Labesse–Waldspurger, Theorem 9.1.2, with descent and the resulting
exchange of the class sum and integration.

## Data and normalization

Let $G$ be connected reductive over a number field $F$. Choose a maximal
split torus and a generic cocharacter defining a minimal pair. Use a
rational twisted space with a base point $\delta_0$ such that
$\theta=\operatorname{Ad}(\delta_0)$ preserves this pair. The condition
on the real dual of the rational character group is
$$
\mathfrak a_G=\ker(\theta-1)\oplus\operatorname{im}(\theta-1).
$$
This is the hypothesis $j(\widetilde G)\ne 0$. The statement supplies
the action on based roots with its transport of standard subgroups,
the relative reflection data, a maximal compact with Iwasawa
decomposition and the bijective restriction used for the height.

Write $A=G(\mathbb A_F)$ and $Z=\mathfrak A_G$. Use the left chart
$g\mapsto g\delta_0$. The character $\omega:A\to\mathbb S^1$ is
continuous and trivial on both $G(F)$ and $Z$. A test $f$ satisfies
`IsAdelicTestFunction`. It is continuous with compact support, has
plot-smooth infinite slices, and is invariant on each side under an
open subgroup at the finite places. There is no archimedean
$K$-finiteness assumption.

The measure on $X_G=ZG(F)\backslash A$ is
`RestrictionSplitCentre.canonicalMeasure`. As in `Adelic.kernel`, use
$f^1(g)=\int_Z f(zg)\,dz$ with `positiveCentreHaarMeasure` and the
normalized rational quotient Haar measure on each
$N(F)\backslash N(\mathbb A_F)$. For a rational coarse class
$\mathfrak o$ the integral there has integrand
$$
\sum_{d\in P(F)\cap\mathfrak o}\omega(y)f^1(x^{-1}d\theta(ny)).
$$
The class is indexed by the rational conjugacy class of the
quasi-semisimple part.

## Order of operations and uniformity

For each compact $\Omega\subset A$ there are a real threshold $c$ and
a finite set $S$ of classes common to all the characters above and all
tests supported in $\Omega$. For every parameter $p$ with
$\alpha(p)\ge c$ for every simple root, form
$$
k^p_{\mathfrak o}(x)=
\sum_{\widetilde P}(-1)^{a_{\widetilde P}-a_{\widetilde G}}
\sum_{\xi\in P(F)\backslash G(F)}
\widehat\tau_{\widetilde P}(H(\xi x)-p)
K_{\widetilde P,\mathfrak o}(\xi x,\xi x).
$$
`Adelic.diagonal` uses the subsets of simple-root orbits, the number
of omitted orbits in the exponent and the strict orbit cutoff. Omitting
the class restriction gives $k^p$. Both arguments of the kernel are
translated by $\xi$.

The assertion includes measurable descent and integrability of the
full and restricted diagonals. The quotient functions pull back to the
displayed formulas, vanish for classes outside $S$, and satisfy the
pointwise sum $k^p=\sum_{\mathfrak o} k^p_{\mathfrak o}$. The absolute
bound and the exchange are
$$
\sum_{\mathfrak o}\int_{X_G}|k^p_{\mathfrak o}(x)|\,dx < \infty,
\qquad
\sum_{\mathfrak o}\int_{X_G} k^p_{\mathfrak o}(x)\,dx
=\int_{X_G} k^p(x)\,dx .
$$
In particular the signed parabolic sum takes place inside the absolute
value. The `Integrable` clauses ensure that the integrals in
`Summable` and `HasSum` are genuine integrals.

## Source

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`.
See lines 1979–1990 for regularity, 4428–4474 for the central condition
and the base point, 8468–8469 and 9217–9220 for the character and
central average, 9444–9456 and 9513–9519 for the full kernel and
diagonal, and 9567–9586 and 9864–9921 for the class sum and Theorem
9.1.2. The erratum at lines 17375–17387 corrects a radical in the
estimate and a different kernel in §9.2. The definition here uses the
§9.1 integral over the radical quotient.
