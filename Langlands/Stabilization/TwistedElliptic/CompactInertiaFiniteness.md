# Compact adelic tests for inertia

Let $F$ be a number field, $\Gamma=\operatorname{Gal}(\bar F/F)$ with the Krull
topology, and $A=\bar F\otimes_F\mathbb A_F$. In `AdelicCohomology`, $A$ is
`GeomAdeles F` and `Adelic.sigma` is the action on its first factor.
Fix an index bound $N\in\mathbb N$, a neighborhood $W$ of $1$ in $\Gamma$,
a compact subset $C$ of the adeles, and a finite subset $D$ of $\bar F$.

`CompactInertiaFinitenessStatement` asserts that only finitely many open
subgroups $U$ of $\Gamma$ of index at most $N$ satisfy the following condition.
For every $\sigma\in W$, take any algebraically closed field $E$ over $F$ in
the same universe as $F$, an $F$-algebra map $e:A\to E$, an $F$-automorphism
$\tau$ of $E$, and a valuation subring $V\subseteq E$. If

* $\tau(e(z))=e((\sigma\otimes 1)z)$ for every $z\in A$,
* $\tau(x)-x\in\mathfrak m_V$ for every $x\in V$, and
* $e(1\otimes a)\in V$ for every $a\in C$ and $e(k\otimes 1)\in V$ for every $k\in D$,

then $\sigma\in U$. In Lean the second condition supplies an element of
$V$ representing the difference and belonging to its maximal ideal.
There is no normality assumption on $U$.

## Origin of the statement

This is a form of Hermite–Minkowski finiteness adapted to the geometric
adelic algebra. The ordinary Galois formulation in
`Langlands.Stabilization.Ordinary.UnramifiedOpenSubgroups` uses images of
local inertia outside a finite set. The tests here include evaluation at a
finite place together with any embedding of $\bar F$ into an algebraic
closure of the completion. Compactness bounds the exceptional places for
$C$ uniformly. Clearing denominators does the same for $D$ and for the
finitely many coefficients needed to force inertia into $W$. Varying the
embedding tests all conjugates of inertia, so the ordinary finiteness
argument applies to the normal cores. The coset action bounds their
indices by $N!$, and each core has finitely many overgroups.
