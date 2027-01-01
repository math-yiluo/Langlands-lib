# Separating the plane powers from the coefficient matrices

The theorem `arthurStandard` proves
[`ArthurStandardStatement`](ArthurStandard.md). Applying the tensor
hypothesis to the power hypothesis gives `Splits m n (min m n)` from
[`ArthurTensorStatement`](ArthurTensor.md). The proof uses the bijection,
equivariance and flip parity in `Splits`. It does not require the separate
odd-dimension assertion.

## One splitting for all coefficient indices

Write $V_r$ for `Space r`, $P_r(g)$ for `plane r g` and
$r_j=(m-j)+(n-j)$ for $0\le j\le\min(m,n)$. The structure `Model`
records the maps $f_j:V_{r_j}\to\mathrm{Grid}(m,n)$ and their properties.
For a full matrix $Z$, `cell` extracts the grid
$Z_{ab}(i,k)=Z_{(a,i),(b,k)}$. The linear map `combine` uses the same
$f_j$ at every pair of coefficient indices, giving

$$
  e(x)_{ab}=\sum_j f_j\bigl((x_j)_{ab}\bigr).
$$

By `cell_combine`, equality of two outputs gives equality of these sums at
each $a,b$. Injectivity of the sum map in `Splits` recovers the whole tuple
of entries there. Conversely, choose a preimage tuple for each $Z_{ab}$
and assemble its $j$th entries into the matrix $x_j$. The grids then agree
at every $a,b$, which implies equality of the full matrices by `cell_ext`.
This proves `combine_bijective` and gives the linear equivalence `equiv`.

## Simultaneous action

Let $T_g$ be `both m n g`, the action of $P_m(g)\otimes P_n(g)$ on a grid.
Expanding the two matrix products in `cell_mul` gives

$$
  \bigl((A\otimes P_m(g))Z(B\otimes P_n(g))^t\bigr)_{ab}
  =\sum_{c,d} A_{ac}B_{bd}\,T_g(Z_{cd}).
$$

Indeed, at plane indices $(i,k)$ the term from $(c,p),(d,q)$ contains
$A_{ac}P_m(g)_{ip}$ on the left and $B_{bd}P_n(g)_{kq}$ on the right.
The transpose accounts for the order $b,d$ and $k,q$. Summing first over
$p,q$ gives the grid action. For $Z=e(x)$, equivariance replaces
$T_g f_j((x_j)_{cd})$ by $f_j(P_{r_j}(g)(x_j)_{cd})$. Linearity and
interchange of the finite sums put the sum over $c,d$ inside each $f_j$,
where it is precisely `onPart A B g (x j)` at $a,b$. This proves `compatible`.

## Transpose and signed interchange

Take equal coefficient index types and $m=n$. Transposition exchanges
$a,b$ and also $i,k$. The latter exchange acts on the image of $f_j$ by
$s_j=(-1)^j$ according to `Parity`. Thus `transpose` proves

$$
  e(\operatorname{swap}(x))=e(x)^t,\qquad
  \operatorname{swap}(x)_j=s_j x_j^t.
$$

Linearity and injectivity of $e$ turn $e(x)^t=\eta e(x)$ into
$\operatorname{swap}(x)=\eta x$. Since $s_j^2=1$, `swap_iff` makes this
equivalent to $x_j^t=\eta s_j x_j$ for every $j$. For $\eta=1$ the even
slots are symmetric and the odd slots skew-symmetric. For $\eta=-1$ these
roles reverse.

Finally, applying `compatible` to $\eta\operatorname{swap}(x)$ gives the
signed interchange formula. The full matrix acted on is $\eta e(x)^t$
and the input to `onPart` in slot $j$ is $\eta s_j x_j^t$. Both parts of
`diagonal` use the same $e$ and hold for every complex $\eta$.
