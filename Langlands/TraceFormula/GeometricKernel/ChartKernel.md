# The modified kernel on the norm-one chart

Müller–Wakatsuki, *Absolute convergence of the spectral side of the twisted
trace formula*, arXiv 2607.18870v3, §12, p. 17, define the modified kernel
with trivial auxiliary character. Use a rational origin $\delta$ and write
$\theta$ for its adjoint action. For the ordinary norm-one group $H$ and
$f$ on $H$ in the chart $x\delta$, the kernel of type $I$ is

$$
 K_I(x,y)=\int_{N_I(\mathbb A)}\sum_{m\in M_I(F)}
 f\bigl(x^{-1}m\theta(ny)\bigr)\,dn,\qquad x,y\in H.
$$

`chartRadicalMeasure` gives the rational lattice covolume one.
`chartRow` inserts the canonical projection onto $H$ so the formula makes
sense also at arbitrary adelic arguments. For norm-one arguments
`chartRow_normOne` proves that the group element already belongs to $H$.
Thus this is the displayed formula with the radical to the right of the
twisted Levi element $m\delta$. The hypotheses use a based action preserving
the chosen minimal pair.

`chartKernel_comparison` uses `comparison` and the Haar comparison in
`CompactLift` for any two-sided adelic test whose canonical central average
is $f$. It gives summability at each radical element, termwise integrability,
summability of the integrals of the norms and both orders of integration.
They agree with the adelic parabolic kernel for the full set of classes.

`chartDiagonal` takes the signed sum over standard twisted parabolics and
rational parabolic cosets with the strict dual-cone cutoffs in `normOneFamily`.
`chartDiagonal_eq` identifies this function with the pullback of the
canonical quotient diagonal. It uses representative independence of the
latter. The measure-preserving quotient homeomorphism transfers integrability
and the integral in `chartIntegral_eq`.

For a restriction of an adelic test the normalized lift supplies the
required central average. `chartIntegral_polynomial` gives absolute
integrability of the modified diagonal at every parameter, polynomial degree
at most the number of simple-root orbits, and invariance under shifts killed
by all simple roots. `chartValue` evaluates this geometric integral at the
Weyl origin as a complex linear functional. `chartIntegral_ordinary`
identifies the identity twist at that origin with `Data.value` on a full
test restricted to $H$. The results here concern the geometric integral
and do not assert its spectral expansion.
