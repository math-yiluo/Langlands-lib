# Mixed frame derivatives on the canonical quotient

Write $\pi$ for the canonical ordinary right action and $X$ for a finite
archimedean frame. `HasFrameSecondDerivative` relates vectors $x,z$ through
all smooth one-parameter subgroups $c_i$ tangent to the frame. For every
test vector $v$ the scalar function
\[
  t\longmapsto \sum_i\langle x,\pi(c_i(t))v\rangle
\]
has a derivative everywhere whose derivative at zero equals
$\langle x,v\rangle-\langle z,v\rangle$. The inner product is conjugate
linear in $x$.

`SmoothEigenrow.frameSecondDerivative` proves this identity with $z=sx$
for real $s$ and an eigenrow of the elliptic operator in the norm-one
projection of $X$. The canonical action factors through the norm-one
projection, so the original flow gives the same coefficient as its
projection. Invariant differentiation twice on that projected flow gives
the required identity from the defining equation of a smooth eigenrow.
`HasFrameSecondDerivative.linearCombination` sums the identities with
conjugated coefficients. The real eigenvalues may vary among the rows.

Suppose $v\in S$ and $x-v$ satisfies `HasNegligibleBoundary` relative to $S$
along each frame flow. Then $x-v\perp S$, so the real part of the second
derivative is $\|v\|^2-\operatorname{Re}\langle z,v\rangle$. If
$\operatorname{Re}\langle z,v\rangle\le R^2\|v\|^2$ with $R>0$ and
$v\ne 0$, this is strictly greater than $-R^2\|v\|^2$.
`HasFrameSecondDerivative.frameDisplacement` applies the displacement
estimate of `TruncationDisplacement` with $A=R\|v\|$. Unitarity gives
norm preservation and subadditivity. Including any prescribed flow in a
family of flows proves the bound $3R|t|\|v\|$ in each direction. The zero
vector satisfies it directly. The argument requires no differentiability
assumption on $v$.
