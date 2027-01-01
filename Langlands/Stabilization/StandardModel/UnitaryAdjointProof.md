# Tangent coordinates for the graph of the pinned involution

`unitaryAdjoint` proves [`UnitaryAdjointStatement`](UnitaryAdjoint.md).
Write $J=\Phi_n^{-1}$ for `form n`, $s$ for `sign n`, and
$\rho(g)=\operatorname{diag}(g,\theta(g))$. The tensor coordinate is
$$
T(Z)=\operatorname{diag}(ZJ,sZ^tJ).
$$
All transposes are ordinary transposes over $\mathbb C$. The argument also
works for $n=0$, with $n-1$ interpreted by natural subtraction.

## The form and the two actions

The signed antidiagonal satisfies $\Phi_n\Phi_n^t=1$ and
$\Phi_n^2=(-1)^{n-1}I$. Thus $J^t=-sJ$, and $s^2=1$.
The formula $\theta(g)=J^{-1}(g^{-1})^tJ$ applied to $\theta(g)^{-1}$,
together with $\theta^2=1$, gives $Jg^{-1}=\theta(g)^tJ$.
Replacing $g$ by $\theta(g)$ gives $J\theta(g)^{-1}=g^tJ$, so
$g^tJ\theta(g)=J$.

For $W=gZ\theta(g)^t$, the two blocks of $\rho(g)T(Z)\rho(g)^{-1}$ are
$$
 gZJg^{-1}=WJ,\qquad
 s\theta(g)Z^tJ\theta(g)^{-1}=sW^tJ.
$$
This proves `conjugate`. Conjugation by `swap n` interchanges the two
blocks, giving $T(sZ^t)$ since $s(sZ^t)^t=Z$. This proves `exchange`.

## Recovering the coordinate from a curve

`CurveTangent` specifies complex derivatives at zero entry by entry.
In `of_tangent`, lift each value of the curve in the range of $\rho$ to
some $g(t)$. Injectivity of the graph gives $g(0)=1$. Restricting to the
two diagonal blocks of the given derivative yields the derivatives $A,B$
of $g(t),\theta(g(t))$ respectively. This obtains all needed derivatives
directly from the curve, without a regularity assumption on the lift.

`deriv_mul` applies the scalar product rule to each finite sum defining a
matrix entry. In `deriv_theta` it differentiates the constant product
$g(t)^tJ\theta(g(t))=J$ to give
$$
 A^tJ+JB=0.
$$
Set $Z=AJ^{-1}$. Substituting $A=ZJ$ and $J^t=-sJ$ gives
$JB=sJZ^tJ$, hence $B=sZ^tJ$. The blockwise derivative `deriv_blocks`
has zero off-diagonal entries. Uniqueness of each scalar derivative
therefore identifies the full tangent with $T(Z)$. The first block
recovers $Z$ by right multiplication by $J^{-1}$, proving uniqueness.

## Realizing every coordinate

For any $Z$, put $X=ZJ$. In `tangent` the curve $g(t)=\exp(tX)$ is a
unit with inverse $\exp(-tX)$ because the exponents commute and sum to
zero. Both curves start at the identity. `exp_entries` composes the
derivative of the matrix exponential along a line with the continuous
linear map evaluating an entry. It gives derivatives $X$ and $-X$ at
zero for these two curves. Applying `deriv_mul` to
$J^{-1}(g(t)^{-1})^tJ$ gives a derivative for the second block, which
`deriv_theta` identifies with $sZ^tJ$. Thus the curve $\rho(g(t))$ in
the graph has derivative $T(Z)$ as required.
