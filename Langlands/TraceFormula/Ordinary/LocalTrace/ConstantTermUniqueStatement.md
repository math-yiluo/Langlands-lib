# Uniqueness of the constant term along a regular region

James Arthur, *A local trace formula*, Publ. Math. IHÉS 73 (1991)
(`arthur-1991-local-trace-formula`, SHA-256
`5e00ef6f25bc851238023223a2025e3e81aea6d37aa2e3faa058032ea36eca97`), p. 8
and the remark after (6.5) on p. 46 (printed pages), asserts that the
coefficients of the exponential polynomial approximating the truncated kernel,
and in particular its constant term $\widetilde J(f)=p_0(0,f)$, are uniquely determined.
`UniqueConstantTermStatement` isolates the constant-term assertion, using
convergence to zero of the error from Proposition 4.5 (p. 34) and a general
finite family of linear forms. This file states it and does not prove it.

## Statement

Let $W$ be a finite-dimensional real normed space and $\Lambda$ a subgroup of
$W$ that is either $W$ itself (Arthur's real case) or a full lattice: discrete
and spanning $W$ over $\mathbb R$ (the $p$-adic case, with $W=\mathfrak a_0$
or $\mathfrak a_0/\mathfrak a_G$ and $\Lambda$ the image of
$\mathfrak a_{M_0,F}$). Let $(\alpha_i)$ be a finite family of real linear
forms on $W$ and $\delta$ a real number such that some nonzero $T_0\in W$ satisfies
$\delta\|T_0\|<\alpha_i(T_0)$ for every $i$. Then
`UniqueConstantTerm Λ (regionFilter Λ α δ)`: every exponential polynomial
$\sum_\chi p_\chi(T)\chi(T)$ on $\Lambda$ (finite-order characters $\chi$,
polynomial $p_\chi$) that tends to $0$ as $\|T\|\to\infty$ with
$\delta\|T\|\le\alpha_i(T)$ for all $i$ has $p_1(0)=0$.

The universe parameters are those of $W$ (`u`) and of the index type of the
family (`v`).

## Why the hypotheses are needed

The strict inequalities at a nonzero $T_0$ make the region contain an unbounded
open cone. The nonzero condition matters for an empty family of linear forms,
where every direction satisfies the inequalities, even in the zero space.
Without an unbounded region the filter
would be $\bot$, and every exponential polynomial would tend to $0$ along it.
The condition on $\Lambda$ makes the characters of finite order factor through
the finite group $\Lambda/N\Lambda$ (trivial for $\Lambda=W$), and makes each
coset of $N\Lambda$ large enough to determine a polynomial on $W$.

## Outline of an argument

Let $N$ be a common order of the characters. On a coset $c$ of $N\Lambda$ the
characters are constant, so there the exponential polynomial is the
polynomial $Q_c=\sum_\chi\chi(c)p_\chi$. Choose a nonzero $w\in N\Lambda$
in the open cone. For a full lattice, approximate $T_0$ in a lattice basis
by a nonzero rational vector inside the cone, then clear denominators and
multiply by $N$. In the whole space take $w=T_0$. For $T\in c$, the points
$T+mw$ escape to infinity and are in the region for large $m\in\mathbb N$
since $w+T/m$ tends to $w$.
A polynomial in $m$ that tends to $0$ is zero, so $Q_c$ vanishes on $c$.
Moving along lines in directions from a basis of $W$ contained in $N\Lambda$
shows that $Q_c=0$ on $W$. Summing over the cosets and using the orthogonality
of characters of $\Lambda/N\Lambda$ gives
$[\Lambda:N\Lambda]\,p_1=\sum_cQ_c=0$.
