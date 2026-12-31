# Translation and uniform step growth of relative height modes

The scalar profiles of a constant term on a standard face include the square
root of the relative split coordinate density. `relative_density_add` proves
that this factor is multiplicative under addition of heights. Translating a
profile therefore amounts to changing its adelic base point and multiplying
by a scalar. This proves translation stability of `relativeHeightModes` by
induction on the span.

For a matrix representation of positive degree with adelic height $H$, a
polynomial bound of degree $r$ on the underlying function gives the one-step
majorant

$$B(v)=\sqrt{\delta(v)}\, H(z(v))^r,$$

where $z$ is the relative split point and $\delta$ is the coordinate density.
This is `relativeStepFactor`. Submultiplicativity of $H$ bounds the majorant
at $v+b$ by $B(v)$ times the majorant at $b$. Iterating and using
$B(v)\le d\le e^d$ gives a bound $C e^{dn}$ along $nv$ for natural $n$.
`relativeHeightModes.growth` extends the bound to the span, allowing $C$ to
depend on the profile.

`exists_relative_growth` uses the uniform polynomial degree for represented
eigenrows and its preservation by the constant term. For fixed induction
data and face, $d=\max(B(v),B(-v))$ works in both directions for all such
rows, independently of the spectral parameter and level. This internal
estimate supplies the growth hypothesis for the radial spectral bound.
It does not bound the dimension of a sum of profile spaces.
