# Restricting a Weyl fibre to a centralizer

This module sets up the right side of the commuting-pair Weyl comparison
in Arthur, *Unipotent Automorphic Representations: Global Motivation*, §8,
Lemma 8.5, pp. 62–63. It retains all normalizer cosets in the given section.

Let $T$ be the torus of a based enumeration for $G$. In any subgroup $H$
containing $T$, connectedness puts $T$ in $H^0$ and maximality follows
from $H^0\subseteq G^0$. Tangent space inclusion makes every root of
$H^0$ a root of $G^0$. The same regular vector therefore defines the
positive roots for $H^0$, obtained by filtering. For a union of components
of $H$, filter the full normalizer representatives of $G$ by membership in
this union. The resulting `fibre` remains complete since right multiplication
by $T$ preserves every component of $H$.

Apply this with $H=C_G(t)$ for $t\in T$. In the tangent space of $G^0$,
the tangent space of $H^0$ is precisely the fixed subspace of conjugation
by $t$, by the exponential curve calculation of `CentralizerReductive`.
On a root vector this conjugation acts by the scalar $\alpha(t)$. Thus
`root` and `positive` identify the surviving roots by $\alpha(t)=1$.
