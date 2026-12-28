# Orders along a coset of roots of unity

This elementary observation is used by `FixedLie` in the regular torus
argument for Arthur, *Unipotent Automorphic Representations: Global
Motivation*, §8, pp. 60–64. For complex roots of unity $a,b$, put
$k=\operatorname{ord}(a)$. Among $a^i b$ for $0\le i<k$ there is either
$1$ or a root of order strictly greater than $k$.

If $b^k=1$, write $b^{-1}$ as a power of $a$. Otherwise $b^k$ is primitive
of order $m>1$. `primitive_lift` finds a primitive root of order $km$ whose
$k$-th power is $b^k$. Starting with a primitive root of order $km$, take
its $k$-th power and choose an exponent coprime to $m$ giving $b^k$.
Surjectivity of the reduction on units modulo $km$ to units modulo $m$
lifts the exponent to one coprime to $km$. The resulting root differs
from $b$ by a $k$-th root of unity, hence is among the indicated points.
