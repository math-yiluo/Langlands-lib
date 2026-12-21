# Analyticity of the weighted limit

The last step of J. Arthur, *Canonical normalization of weighted
characters and a transfer conjecture* (1998), Proposition 2.3, p. 8,
uses regularity of a weighted sum of the functions $d_Q$ in the
imaginary twist and displacement. `AnalyticWeightStatement` isolates
the passage from jointly analytic chamber functions to an analytic
weighted value by a Taylor coefficient formula. The formula below is
derived from homogeneity of the chamber denominators.

## One regular direction

Use the root set $R$, Levi space $a$, parabolics $S$, and volume
normalization of [$(G,M)$-families](../../../LinearAlgebra/GMFamilies.md).
Set $k=\dim(a\cap\mathfrak a_G^\perp)$, where $\mathfrak a_G$ is the
central space of $R$. Fix $\xi\in a^*$ for which all $\theta_S(\xi)$
are nonzero. For a collection $c$ of chamber functions define
$$
 H_c(t)=\sum_S c_S(t\xi)\theta_S(\xi)^{-1},\qquad
 W_\xi(c)=\frac{1}{k!}\frac{d^k}{dt^k}H_c(0).
$$
These are `raySum` and `rayWeight`. The real parameter $t$ scales the
imaginary displacement, and the factors of $i$ are already present
in $\theta$. This convention also covers $k=0$.

## Local dependence on parameters

Let $X$ be a real normed space and $x\in X$. Suppose each chamber
function $(y,\Lambda)\mapsto c(y)_S(\Lambda)$ is real analytic at
$(x,0)$. Suppose also that near $x$ the function $z(y)$ is a weighted
limit in the sense of [`HasWeight`](RootCorrection.md), taken through
the common domain of the chamber fractions.

The assertion is that $z(y)=W_\xi(c(y))$ throughout a neighborhood
of $x$ and $z$ is real analytic at $x$. Indeed the chamber denominators
are homogeneous of degree $k$, so on the punctured ray the sum is
$t^{-k}H_{c(y)}(t)$. A finite limit forces the coefficients below
degree $k$ to vanish and selects the coefficient of degree $k$.
Only the regularity of the chamber numerators at the base point and
existence of the limits nearby enter the assertion. In particular it
does not infer analyticity from smoothness of the weighted value alone.
