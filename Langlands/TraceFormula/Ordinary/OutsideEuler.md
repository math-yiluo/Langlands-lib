# Finite-place determinant factors and enlargement of the omitted set

This module specializes the rank-one argument to unramified determinant
factors. Its source is the normalizing ratio immediately before (3.7) in
J. Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§3, p. 42, and the splitting used on p. 44. The local estimates below
are derived directly from the polynomial and the exponential twist.

## One weight space

An `EulerBlock` consists of $q>1$, a nonzero real coordinate scale $k$,
and a complex polynomial $P$ with $P(0)=1$. With $t$ real put

$$
 z(s,t)=\exp(-(s+i k t)\log q),\quad
 L(s,t)=P(z(s,t))^{-1},\quad r(t)=L(0,t)/L(1,t).
$$

These are `argument`, `factor` and `ratio`. The constructor `ofMatrix`
uses the reverse characteristic polynomial of a finite complex matrix $A$.
`eval_ofMatrix` proves $P(z)=\det(1-zA)$ by commuting polynomial evaluation
with the determinant. The matrix may represent the action of a Frobenius
class on a weight space. No eigenvalue size condition is needed.

The regular domain requires both denominators at $0,1$ to be nonzero.
The exponential curve has nonzero derivative and sends punctured neighborhoods
into punctured neighborhoods. Since $P(0)=1$, the complex analytic identity
theorem gives isolated zeros. Pulling back gives `eventually_nonzero`, hence
a dense open regular domain. On it the ratio is analytic and nonvanishing.
Its period is $2\pi/(-k\log q)$.

## Opposite factors and finite sets

`unramified` takes the positive factor to be $r$ and the negative factor to
be $\overline r$ in the same real coordinate. This is an explicit choice
of paired data. The module does not construct a Satake class or prove that
an automorphic representation supplies this pairing. The opposite to
positive quotient is meromorphic on the real axis by conjugating the two
analytic denominators. It has modulus one on the regular set and the period
computed above. `unramified_slope` applies the periodic estimate of
`OutsideUnitary`, and `extends_unramified` gives the analytic extension
and weighted integral estimate in every relative rank.

For a finite set $T$ of added places, `finiteDomain` intersects the regular
domains and `finiteCoefficient` continues the coefficient of their product.
`extends_finite` proves the estimates by splitting over the places, so no
common period across places is required. Given the extensions $p,q$ of the
original outside factors and their quotient by this finite product,
`change_unramified` proves

$$
 p_L=\operatorname{combine}(q,\operatorname{finiteCoefficient}(T))_L
$$

on the entire parameter space of every Levi $L$. The original and quotient
extensions may use different open dense regular domains. Intersect these
with the added-place domains, apply `change` on the intersection, and use
uniqueness of continuous extension on every Levi occurring in the sum.
