# The ambient maximal torus of a translated torus

This derives the torus relation underlying the normalizer calculation in
Arthur, *Unipotent Automorphic Representations: Global Motivation*, §8,
pp. 60–64. Let $G$ be reductive, $H=G^0$, $s\in G$ of finite order, and
$A$ a maximal torus of $H_s^0$. Then $A$ lies in a unique maximal torus
$T$ of $H$. In fact $T=C_G(A)^0$, the connected fixed subgroup of $s$
on $T$ is $A$, and the normalizer of $sA$ in $H$ normalizes $T$.

Put $C=C_G(A)^0$. It is connected reductive by `TorusCentralizer` and
$s$ normalizes it. The connected centralizer of $s$ in $C$ is contained
in $A$ by the maximal torus centralizer bound inside $H_s$. Hence that
connected centralizer is central in $C$.

`commute` treats any connected reductive group with this centrality
property. A fixed tangent vector exponentiates into the connected fixed
subgroup. Differentiating conjugation shows that the vector is central in
the Lie algebra. The Killing radical is central by `TangentKilling`, so
`FixedLie.abelian` gives an abelian Lie algebra. Commuting matrices have
commuting exponentials. Applying density of exponential curves twice gives
commutativity of the group.

A maximal torus $T$ containing $A$ exists by `MaximalTorus.exists_over`.
It lies in $C$, and commutativity puts $C$ in the connected centralizer
of $T$, proving equality. The same centralizer bound in $H_s$ identifies
the connected fixed subgroup on $T$. Finally, normalizing $A$ preserves its
connected centralizer, giving `RegularSlice.inclusion` for the normalizer
of the translate.
