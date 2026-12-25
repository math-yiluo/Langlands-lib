# Removing singularities of the opposite-root quotient

`axisRatio_analytic` proves [`AxisRatioStatement`](AxisRatio.md).
It is universe polymorphic: it proves `AxisRatioStatement.{u,v}` for
arbitrary universes `u` of the index type and `v` of the real normed
space. The proof uses the order of a meromorphic germ and the norm of the
quotient along one line.

Fix an imaginary point $it$. Since $r$ and $s$ are meromorphic there,
their quotient is meromorphic. Mathlib's meromorphic normal form on
the imaginary axis agrees with the quotient throughout a sufficiently
small punctured complex neighborhood of $it$. This gives `ratio_eq`.
If both factors are analytic there and $s(it)\ne0$, the ordinary
quotient is already in normal form at the point, giving `ratio_regular`.

The order of $r$ is finite, so $r$ cannot vanish identically in a
punctured neighborhood. By isolation of zeros it is nonzero on a
sufficiently small punctured neighborhood. The map $u\mapsto iu$
takes the punctured neighborhood filter of $t$ to the punctured
neighborhood filter of $it$ by continuity and injectivity. Hence the
adjoint identity gives
$$
 \left|\frac{r(iu)}{s(iu)}\right|
    = \frac{|r(iu)|}{|\overline{r(iu)}|}=1
$$
for all sufficiently close $u\ne t$. In `ratio_norm_limit` this gives
limit one for the norm of the normalized quotient along the axis.

If the order of the normalized quotient were negative, its norm would
tend to infinity on the punctured complex neighborhood filter, hence
also along the imaginary line. This contradicts the finite limit.
Nonnegative order for a meromorphic function in normal form implies
analyticity. Continuity and uniqueness of the norm limit now give
modulus one at $it$ itself, so the value is nonzero.

Finally `ratio_comp` restricts scalars to $\mathbb R$ and composes
with the imaginary coordinate of any real analytic function. Applying
this to the base coordinate and its half shift gives analytic numerator
and nonvanishing analytic denominator. The finite product is therefore
jointly analytic. Norms multiply to one, and each factor equals one
at zero displacement by cancellation of a nonzero value.
