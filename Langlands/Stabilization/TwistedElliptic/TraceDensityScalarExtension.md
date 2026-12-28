# Transfer of a trace chart after scalar extension

The local chart in `SpecialTransport` uses derivatives of matrix entries
over a nontrivially normed field $K$. In an inner comparison the conjugating
matrix can have entries in a larger algebra. `TraceDensity.Chart.transfer`
handles this case using only linear algebra over $K$ in addition to the
strict derivatives in the given chart.

Let $f:S\to T$ be a topological group isomorphism of the subgroups in the
two charts. Suppose $N(fg)=A M(g) A^{-1}$ after entrywise extension to a
commutative $K$-algebra $R$, where $A$ is invertible over $R$. For every
$K$-linear functional $w$ on $R$, the $(i,j)$ entry gives

$$
w(1) N(fg)_{ij}
 =\sum_{k,a}w(A_{ia}(A^{-1})_{kj}) M(g)_{ak}.
$$

Take $g$ from the original parametrization. The right side has a strict
derivative at zero by linearity. A supplied functional with $w(1)=1$ thus
gives the derivatives for the chart obtained by composing with $f$, with
the same radius. No topology on $R$ is needed.

For `transfer_tangent`, use the formula again with arbitrary $w$.
Uniqueness of derivatives, evaluated on the coordinate vectors, gives
the tangent conjugacy after applying $w$. The algebraic dual separates
points, so the conjugacy holds over $R$. If $R$ is nontrivial, injectivity
of the scalar map and cyclic invariance of trace give equality of the Gram
matrices over $K$ (`transfer_gram`). Finally `transfer_tube` identifies
the transferred tube for the singleton identity with the image under
$f$ of the original one, both taken inside the respective subgroups.
