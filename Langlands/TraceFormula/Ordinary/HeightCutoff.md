# Integrating the ambient height cutoff

Arthur, *A Stable Trace Formula I*, §3, p. 39, defines the local weighted
character using a test extending the given one from the height subgroup.
On pp. 48–49, the passage from (3.14) to (3.15) separates relative twists
from twists of the ambient group. This module computes the scalar from a
product extension in the latter directions. The particular choice of a
smooth bump and the scaled coordinates below give an implementation of
Fourier restriction at zero.

## Inversion

For a finite-dimensional real inner product space $E$ with its Borel
structure and Euclidean volume, take a smooth bump $b$ about zero. Put

$$
 B(\xi)=\int_E e^{i\langle\xi,2\pi Y\rangle} b(Y)\,dY.
$$

`heightTransform_inversion` proves $B$ integrable and $\int_E B=1$.
The complexification of $b$ is a Schwartz function by smoothness and
compact support. The positive sign makes $B$ its inverse Fourier
transform in the Mathlib convention, hence also Schwartz. The forward
transform of $B$ at zero equals $b(0)=1$.

## Height coordinates

Take $E=\mathfrak a_N\cap\mathfrak z^\perp$ from `FullAxes`. Its chart
sends the full twist measure of $N$ to Euclidean volume by assumption.
`cutoff` is $B$ composed with this chart, so `cutoff_integrable` and
`integral_cutoff` follow by change of variables.

A `HeightSection` supplies local points $s(Y)$ of height $2\pi Y$.
Thus $dY$ in this calculation is volume in the scaled coordinates.
For a twist $\tau$ with chart coordinate $\xi$ and $x$ in the local
height subgroup, `HeightSection.twist` evaluates the character at
$s(Y)x$ as $e^{i\langle\xi,2\pi Y\rangle}$ using its triviality on $x$.
Consequently, given a measure $\nu$ on a measurable space $Q$, a choice
$x(q)$ in that subgroup and a scalar function $c$ on $Q$,
`HeightSection.integral` gives

$$
 \int_E\int_Q \tau(s(Y)x(q)) b(Y)c(q)\,d\nu(q)\,dY
 = B(\xi)\int_Q c(q)\,d\nu(q).
$$

The proof takes constants through the two Bochner integrals in their
given order. The equality uses the total integral convention. Applications
must separately supply the section and the identification of the local
integrated action with this product integral.
