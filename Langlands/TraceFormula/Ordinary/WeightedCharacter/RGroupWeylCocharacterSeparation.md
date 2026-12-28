# Separation of Weyl translates modulo compact subgroups

Let $S$ be a closed split torus in an affine group scheme $G$ over a
Hausdorff topological ring $F$ whose underlying ring is a field. Let
$c$ be a cocharacter of $S$, let $M$ be its centralizer in $G$, and take
$t\in F^\times$ with $t^k\to 0$ as $k\to\infty$. Put $z=c(t)$ in $G(F)$.
For rational normalizer elements $n,m$ with $mn^{-1}\notin M(F)$, set
$y_n=n^{-1}zn$ and $y_m=m^{-1}zm$. Then
`RGroup.WeylCocharacterSeparationStatement` asserts that for every compact
$C\subseteq G(F)$ in the rational point topology,

$$
(y_n y_m^{-1})^k\notin C
\qquad\text{for all sufficiently large natural numbers }k.
$$

This is an internal separation lemma for Weyl parameters. In particular,
no compact subgroup can contain the ratio in the display. The reason is
that the two inverse translates of the cocharacter are distinct. Some
character pairs positively with their difference by perfect duality, so
`eventually_cocharPoint_pow_not_mem_compact` applies to that difference.
