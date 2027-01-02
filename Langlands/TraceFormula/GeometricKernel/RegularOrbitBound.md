# Uniform bounds on the full regular orbit

For a compact set $\Omega$ in the adelic group let $U$ be the fixed positive
centre. The set `fixedWindow` is the preimage in $U$ of
$\Omega\Omega^{-1}$. It is compact because the inclusion of $U$ is a
closed embedding. This auxiliary set gives an order-zero estimate for the
central average. If the integral at $g$ is nonzero, take $u$ with
$f(ug)\ne 0$. Whenever $f(vug)\ne 0$, both $vug$ and $ug$ lie in
$\Omega$, so $v$ belongs to the window. Right invariance gives

$$
  |\operatorname{fixedAverage}(f)(g)|
  \le r\,\operatorname{vol}_U(U\cap\Omega\Omega^{-1})
$$

for any nonnegative bound $r$ on $|f|$ on $\Omega$, provided the support
of $f$ lies there. The zero integral also satisfies this estimate.

For a fixed regular class and truncation parameter assume `SplitRegular θ`.
The compact cover in `RegularOrbitSupport` supplies a common compact set
of representatives in the norm-one group wherever `leviMajorant` is
nonzero. The bound `leviMass_bound` there and the preceding estimate give
`leviMajorant_bound` on the entire full orbit. The full orbit measure is
finite on compact sets by its product description. Restricting to the
common compact support and using measurability proves integrability for
continuous tests and bounds the integral by a constant times $r$.

`FlagMeasures.fullOrbital_bound` uses this majorant for every continuous
circle character and includes both the Jacobian and the covolume in the
estimate for the value. The all-parameter weighted formula then yields
`integrated_regular_bound` on the geometric test space for characters
trivial on the rational points and the canonical positive centre. The
constant may depend on the class, parameter, compact set and measure data.
