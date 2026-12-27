# Product coordinates on the local group

Arthur, *A stable trace formula I*, §3, p. 39, integrates over full twists
in the definition of the local weighted character. The passage to relative
twists on pp. 48–49 motivates the following decomposition. It uses the pairing and the
$2\pi$ normalization of `HeightCutoff`.

Let $s$ be a height section for $N$ and write $D_N$ for the local height
domain. `zero_of_mem` shows that $s(Y)\in D_N$ forces $Y=0$. Indeed all
full twists are trivial on $D_N$. If $Y\ne 0$, the twist with chart
coordinate $Y/(2\|Y\|^2)$ takes the value $\exp(i\pi)$ at $s(Y)$.

`Splits` assumes that the section is continuous, carries addition to
multiplication, commutes with $D_N$, and covers the local group modulo
$D_N$. Under these hypotheses `product` is a continuous homomorphism
$(Y,x)\mapsto s(Y)x$ onto the local group. Its kernel is trivial by the
preceding observation and $s(0)=1$. The height domain is locally compact by
the measure data and second countable, so the source is sigma compact. The
local group is locally compact since extension by the identity is a closed
embedding into the adelic group, with restriction as a continuous left
inverse. The open mapping theorem now gives continuity of the inverse.
`coordinates` is the resulting topological group isomorphism from the local
group to the product. The formulas for a section point and for a domain
point follow by setting one of the factors to the identity.
