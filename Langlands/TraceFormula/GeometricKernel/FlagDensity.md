# Compact support in the centralizer

Write $H=G(\mathbb A)^1$, $C=H_d$ for the full twisted centralizer of a
rational point $d$ and $\Delta=C\cap G(F)$. The function
`centralizerFlagDensity` on $\Delta\backslash C$ is
$$
 g_x(\Delta c)=\omega(c)w_p(d,cx).
$$
Its integral for the rational measure in `OrbitalMeasures` is definitionally
`centralizerFlagWeight`. The formula at every lift follows from
`flagWeight_mul` under `b.Transports` and triviality of $\omega$ on rational
points. For continuous $\omega$, `measurable_centralizerFlagDensity` follows
by measurable descent.

These estimates are derived from `FlagReduction.compact_cover`. Given compact
$S\subset H$, use reduction for the compact image of $S$ under
$x\mapsto x^{-1}d\theta(x)$. If $x\in S$ and $g_x(\Delta c)\ne 0$, then
$cx$ has the same image as $x$ and the flag weight at $cx$ is nonzero.
Thus $\Delta cx$ has a lift in a fixed compact set $Y\subset H$.
Writing that lift as $c'x$ yields $c'\in C\cap YS^{-1}$ representing
$\Delta c$. This intersection is compact because $C$ is closed.

`FlagReduction.centralizer_compact_bound` bounds the densities on this
common support by the compact bound for the flag weight on $Y$.
`FlagReduction.centralizer_integrable` proves compact support, absolute
integrability, and a common upper bound on the integral of the norm and the
norm of the integral. The bound is uniform for $x\in S$ and continuous
unitary characters trivial on rational points. Only finiteness of the
compatible measure on compact sets is used. No ellipticity or regularity
of $d$ is assumed.
