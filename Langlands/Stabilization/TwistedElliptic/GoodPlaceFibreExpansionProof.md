# Separating and integrating the fibres

`goodPlaceFibreExpansion` proves `GoodPlaceFibreExpansionStatement`.
For $f(g)=w(g)b(p(g))$, let $B$ be the image of the compact topological
support of $f$ under the continuous map $J$ in `HasRationalLabels`.
`PrimitiveAdelicHeight.finite_inter_rational_range` gives finiteness of
the principal vectors in $B$. The principal map is injective, so their
preimage in $F^n$ is finite. Its image $S$ under $r$ contains the label
$c(p(g))$ whenever $g=x^{-1}qx$ with $q$ rational and $f(g)\ne 0$.
This includes $g=1$ if $f(1)\ne 0$.

For each $z$, total separation supplies a clopen set containing $z$ and
excluding any specified $t\in S$ distinct from $z$. Take a finite
intersection to obtain $U$ with $t\in U\iff t=z$ on $S$. Multiply $b$
by the characteristic function of $c^{-1}(U)$. This function is locally
constant by continuity of $c$, and the product retains compact support.
On every conjugate of a rational point the resulting tensor gives exactly
the required singleton cutoff, since the tensors vanish at the points
where $f$ vanishes. Thus `GaugeLevel.integrable_awayDiagonal` applies to
each fibre. It yields summability at each $x$ and integrability of the
remainder with the identity term subtracted in that fibre.

For $z$ outside $S$ the fibre is identically zero. On summing over $S$,
pointwise summability permits interchanging the finite sum with the
rational sum. Each nonzero summand occurs once, as does the subtracted
identity value if nonzero. Integration commutes with the finite sum of
integrable remainders, which gives the stated `HasSum` over all labels.
This argument needs no interchange of the rational sum with integration
on the fundamental domain.
