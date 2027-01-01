# Finite differences of translated sums

This calculation is motivated by the signed sum of parabolic cutoffs in
`FlagLinear`. A change in the truncation parameter can be compensated by
translating the centralizer variable separately for each flag. The
individual cutoffs need not be integrable, so the argument always
integrates a combined sum.

`TranslatedSum` means that $g_n(x)=\sum_{i\in S} f_{i,n}(x)$ for a
finite set $S$, with translations $z_i$ satisfying
$f_{i,n+1}(x+z_i)=f_{i,n}(x)$ on an additive commutative group.
For $i\in S$, form
$$
 h_n(x)=g_{n+1}(x+z_i)-g_n(x).
$$
The $i$ term disappears. Commutativity ensures that every remaining
difference still satisfies the same translation identity as its original
summand. Inducting on the size of $S$ recovers at $n=0$ any property
known at every $n\ge1$ which holds for zero and is preserved under
translation and subtraction. In particular, this recovers integrability
for a right invariant measure with measurable translations.

Writing $a_n=\int g_n$, translation invariance gives $\int h_n=a_{n+1}-a_n$.
The same induction in `TranslatedSum.extrapolate_integral` gives
$$
 a_0=\operatorname{extrapolate}_d(n\mapsto a_{n+1})
 \qquad(d\ge |S|).
$$
Indeed, after recovering $\int h_0$ from the later differences with
order $d-1$, subtract it from $a_1$. The bound on $d$ is sufficient for
this recursion and carries no claim of optimality.

## Passing to a second integral

Extrapolation commutes with multiplication by a fixed scalar and with
integration of integrable samples, by its recursive subtraction formula.
Suppose the integrals at $t+(n+1)u$ equal a polynomial of degree at most
$d$, and the integrand at $t$ is recovered pointwise from these samples
by extrapolation of order $d$. Then `integral_of_extrapolate` proves
absolute integrability at $t$ and identifies the value there with the
same polynomial, using `Truncation.extrapolate_eq`.
