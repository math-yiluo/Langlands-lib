# Removing a good finite factor from a fixed cuspidal test

`GoodPlaceAwayFactorStatement` concerns a semisimple group $A$ over a
number field $F$ with a gauge level $a$. Fix a smooth adelic test $f$
with $f(1)=1$. Assume that $\int_N f(xny)\,dn=0$ for all $x,y$ and every
adelic radical $N$ of a proper rational parabolic, with the measures of
`SemisimpleCuspidalKernelStatement`.

For all but finitely many finite places $v$, delete the component of $x$
at $v$ by multiplying $x$ by the inverse of the one-place inclusion of
$x_v$. Write $e_v(x)$ for the result. The assertion is that
$w_v(x)=f(e_v(x))$ satisfies `GaugeLevel.IsAwayFactor` on every rational
fundamental domain for the measure induced by $a$. The local variable may
be taken in any topological group $L$ equipped with a continuous group
isomorphism $i:L\simeq A(F_v)$ with continuous inverse. The projection
is then $p(x)=i^{-1}(x_v)$ and the insertion is the one-place inclusion
composed with $i$.

In detail, $w_v$ is continuous, is one at the identity, and is invariant
under the inserted group on both sides. Multiplication by $b\circ p$ gives
compact support for every Schwartz–Bruhat function $b$ on $L$. For every
compact open subgroup $K$ of $L$, each bounded operator on the domain
realizing the rational kernel of $w_v(1_K\circ p)$ is trace class.

This is an internal criterion for the analytic part of
`GoodPlaceKernelMatchingStatement`. It is motivated by changing a local
factor while retaining cuspidality at an auxiliary place. The exceptional
set is chosen before the local identification, domain and subgroup. The
criterion leaves the choice of the original tests and comparison of their
nonidentity terms separate.
