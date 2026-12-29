# Volume of sets of bounded quotient width

For $G=\mathrm{SL}_2(F)$ over a locally compact nontrivially normed ultrametric
field, let $K$ be the integral subgroup and $M$ the diagonal torus.
Write $dq$ for the pushforward of group Haar measure $dg$ restricted to the
height slice of `SLTwoSlice`. The exact estimate `sliceMeasure_width_volume` is

$$
 dq\{q\in G/M : \operatorname{quotientWidth}(q)\le\log\|a\|\}
   = dg(K)\, |a|_F \qquad (\|a\|\ge 1).
$$

The right side uses `normalizedAbs`, the factor scaling additive Haar measure.
The width on the left uses the given field norm. This distinction permits an
arbitrary normalization of that norm.

The formula is derived directly from `exp_quotientWidth_of_mem`. Introduce
`lowerShear` $n(u)=\left(\begin{smallmatrix}1&0\\ u&1\end{smallmatrix}\right)$,
which adds $u$ times the second column to the first under right multiplication.
The slice condition means that the second column has maximum norm one.
Pivot on one of its unit entries and use the determinant to see that some
$x n(u)$ lies in $K$. Conversely, such membership implies the slice condition
by invariance of the row norm of the inverse under integral right multiplication.
If one $u$ works, the full set is $u+\mathcal O_F$ by the subgroup property.
The Cartan radius of $x$ is then $\max(1,\|u\|)$.

Compute the product measure of $\{(x,u): x n(u)\in K,\ \|u\|\le R\}$ for
$R\ge1$ in two orders. At each $x$ in the slice with radius at most $R$, the
section has additive measure $\mu(\mathcal O_F)$, and elsewhere it is empty.
At each allowed $u$ the section has measure $dg(K)$ by right invariance.
For $R=\|a\|$ the closed ball of radius $R$ is $a\mathcal O_F$. Cancel its
unit ball factor, which is positive and finite, to obtain the formula.
