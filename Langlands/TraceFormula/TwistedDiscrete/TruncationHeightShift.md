# Linear control of the truncation shift

Let $K$ be a maximal compact subgroup giving an Iwasawa decomposition for
the minimal parabolic. For a smooth directional flow $c$ at infinity, set
$u(t)=p(\iota_\infty(c(t)))$, where $p$ removes the positive central
factor. Write $H$ for the minimal Iwasawa height.
`exists_weight_height_displacement` gives, for each simple root $\beta$,
a constant $C_\beta$ such that for $|t|\le 1$ and every adele $x$,
\[
 |\varpi_\beta(H(x)-H(xu(t)))|\le C_\beta |t|.
\]
Here $\varpi_\beta$ is the full fundamental weight. The function `truncationAlong` sends a base parameter $T$, direction $v$ and signed displacement $a$ to $T+av$. For every vector $v$
strictly positive on the simple roots, `exists_linear_truncationShift`
produces $B\ge0$ such that the shift condition of `TruncationNesting`
holds from $T$ to $T+B|t|v$ for $u(t)$, simultaneously for all $T$ and
all $|t|\le1$.

The proof uses the smooth height pairings of `AdelicSmoothIwasawaHeight`.
Lift the weight to a real character parameter of the minimal parabolic
and complexify it. Its height pairing on the infinite factor is a smooth
function $f$ vanishing at the identity. By `NormOneFrame`, $u(t)$ is the
image of a smooth path $a(t)$ in the infinite factor, starting at the
identity. The height increment at $x$ is obtained from the height of
$ku(t)$ for some $k\in K$. Right $K$-invariance reduces the pairing to
$f(k_\infty a(t) k_\infty^{-1})$.

The derivative in $t$ of this expression is jointly continuous in the
conjugating element and time. The proof computes the partial derivative
in tangent coordinates, where the source and target of the slice are
normed spaces. Compactness of the projection of $K$ times $[-1,1]$ bounds
its norm. The mean value inequality gives the uniform displacement bound.
Finally each $\varpi_\beta(v)$ is positive by `fullWeight_pos_of_simple_pos`.
A nonnegative upper bound for the finite family
$C_\beta/\varpi_\beta(v)$ supplies $B$, also when the family is empty.
