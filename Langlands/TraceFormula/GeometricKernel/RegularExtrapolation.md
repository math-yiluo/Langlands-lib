# The norm-one regular orbital formula at every parameter

For a regular rational point $s$, let $H=G(\mathbb A)^1$ and let $C$ be
its twisted centralizer in $H$. Fix orbital measures `M`, a character
$\omega$ of the adelic group, continuous and trivial on rational points and
the canonical positive split centre, and a test function $f$ in `tests F G`.
Assume the twist fixes the indicated pair and the based action transports
the parabolic data.

`integrated_regularFlagOrbital_all` proves absolute convergence of the
weighted integral on $C\backslash H$ and its equality to the continued
regular class term `integrated` at **every** parameter $p$. This concerns
the outer integral of `flagOrbitalFunction`. It requires neither rank one
nor the `SplitRegular` hypothesis on the centre.

The argument combines two bounds. The number of twist orbits of the
simple roots bounds the degree of the continued term by
`regularFlagOrbital_continues`. The number of incident flags bounds the
order needed for `heightWeight_extrapolate`. The maximum of the two is
`regularExtrapolationOrder`. It need not be sharp.

Indeed, `normOneWeight_extrapolate` uses the covolume formula to transfer
the height identity to the rationally normalized weight. By
`flagOrbitalFunction_factor`, the remaining orbit factor is independent of
$p$, so the same extrapolation holds pointwise on $C\backslash H$.
Choose $u$ so that $p+(n+1)u$ is deep for every natural number $n$.
There `integrated_regularFlagOrbital` gives both integrability and equality.
`integral_of_extrapolate` takes a finite linear combination of those
integrands and computes its integral by polynomial extrapolation. This
proves convergence at $p$ without a uniform majorant along the ray.
