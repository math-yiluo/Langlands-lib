# Characters of total Weil cycles

Let $p$ map a topological group $W$ into the absolute Galois group of
a number field, and let $f\colon S\to T$ be a map of tori. The pairing
from `MarkedChains` evaluates a continuous degree-one dual class on total
Weil cycles. `TorusDual.mem_range_pairing_iff` characterizes its image
when $p$ is continuous. A character of the cycle group with values in
$\mathbf C^\times$ belongs to the image precisely when it satisfies all
three conditions below.

* For each cocharacter $x$ of $T$, near $1$ the bars $[w,x]$ are cycles
  and their values agree there with a function of $w$ continuous at $1$.
  This is `RegularBars`. The neighborhood can depend on $x$.
* The character kills the product relations of `WeilRelations`.
* It kills the relations involving $f_*$ and the vertex.

For necessity, represent the class by a pair $(a,b)$. The Galois action
on the lattice is locally constant, so near $1$ the bar with weight $x$
is a cycle. Its value is $a(w)(x)$. The two relations evaluate to $1$
by the two equations in `weilComplex`.

## Recovering a dual class

`existsUnique_of_relations` uses divisibility of $\mathbf C^\times$
to extend the character algebraically from cycles to chains via
`Langlands.Topology.exists_complex_character_extension`. The single bars
and vertices determine the extension, giving the coordinates $a(w)$ and
$b$. Evaluating the relations yields

$$
a(wv)(x)=a(w)(x)a(v)(x^w),\qquad
a(w)(f_*y)=b(y)^{-1}b(y^w),
$$

where the superscript denotes the inverse Galois action. The extension
agrees with the prescribed character on bars near $1$. Hence every
coordinate of $a$ is continuous there. The first equation, with
$u=v(v^{-1}u)$, expresses the coordinate near $v$ through a coordinate
near $1$. This proves continuity everywhere. The resulting class has
the prescribed pairing, and injectivity of `pairing` gives uniqueness
independently of the algebraic extension.

## Application to transfer

For the elliptic resolution and finite splitting level of `WeilCycles`,
take a character of the degree-zero adelic class group whose pullback by
transfer satisfies `RegularBars`. The two relations hold by `WeilRelations`,
so `TorusClass.AtLevel.dualClass` is defined and `pairing_dualClass`
computes its pairing as that pullback. If the factor set represents the
arithmetic class and the map onto the relative extension is surjective,
`dualClass_eq_iff` distinguishes any two such characters by lifting each
adelic class using `WeilFixed`. These statements retain the local
continuity test as a hypothesis on the pullback.
