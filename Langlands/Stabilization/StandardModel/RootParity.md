# The sign at a fixed torus point

This is a character calculation for the centralizer comparison of Arthur,
*Unipotent Automorphic Representations: Global Motivation*, §8. It uses
`RootOrientations` and the explicit matrix definition of `rootSign`.

Let $P$ denote the positive roots, $B$ the positive members of opposite
pairs, and $\eta=\prod_{a\in B}a$ the character `parity`. Suppose $w$ acts
on characters by pullback along $z\mapsto w^{-1}zw$, and
$w^{-1}zw=vz$ with $v^2=1$. Thus $t=z^2$ is fixed by $w$. Put
$P_t=\{a\in P:a(t)=1\}$. The theorem `weyl` gives

$$
\epsilon_{P_t}(w)=\epsilon_P(w)\eta(v)
$$

in $\mathbb C$. The intermediate theorem `sign` only needs a root map with
the stated effect on characters at $z$.

`filtered` writes the sign as a product over $B$. A positive root $a$ which
changes sign has a negative counterpart because $-wa$ is a root and the
root map is invertible. For such an $a$, the condition $a(t)=1$ implies
$(-wa)(t)=1$. Thus the contribution to the filtered sign is $-1$ exactly
when $a(t)=1$ and $-wa\in P$.

To compare the products, use $F(x)=x$ for $x^2=1$ and $F(x)=x-x^{-1}$
otherwise. This is nonzero on $\mathbb C^\times$. Multiplication of $x$
by a square root of unity multiplies $F(x)$ by the same scalar. Inversion
preserves $F(x)$ in the first case and negates it in the second case.
Consequently the filtered sign factor times $F$ evaluated at the positive
representative of $wa$ at $z$ equals the full sign factor times
$a(v)F(a(z))$. This is `local_factor`. Multiplying and using the permutation
of $B$ cancels all the $F$ factors and proves the identity.
