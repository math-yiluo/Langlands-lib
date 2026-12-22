# Support of an intermediate translated cutoff

For a truncation point $t$, a group element $g$ and a conjugator $z$, put
$H=H_0(g)-t$ and $X=H_0(g)-H_0(gz)$. The term `translatedTerm` in
`OrbitCones.tauHat_sub` with indices $I,J$ is
$$
 B(H)_{IJ}\,\Gamma(H,X)_{J,\mathrm{full}}.
$$
Here $B$ includes the sign for the relative interval. This module derives
a support estimate for each term, before summation over $J$.

## A single dominating chamber

`displacementSize` is the sum of the absolute full weight coordinates of
the fixed representative $X^*$ over ordinary simple roots outside $R_J$.
Suppose the size is at most $C$ and the term is nonzero. At
$y=(H^*)_J$, the projection to the annihilator of $R_J$, the simple
roots in $R_J$ vanish. All other simple roots are bounded in absolute
value by `gamma_support` and `rootValue_orbit`. Each orbit weight $W_o$
kills the joint kernel of the simple roots, so it belongs to their span.
Induction in that span bounds $|W_o(y)|$ by a constant $M_o$ independent
of $H$ and $X$.

For $o$ outside $I$, the inequality $W_o(y)\le W_o(H)$ follows from
positivity of the indicated relative weight if $o$ lies in $J$. Otherwise
$W_o$ kills the coroot span for $R_J$ and equality holds. Surjectivity
of the orbit projection gives $q$ with $W_o(q)=-M_o-1$ outside $I$.
Thus `exists_dominating_shift` puts the support in the strict dual chamber
for $I$ at $H-q$.

## Compact sets of translations

In an Iwasawa decomposition the displacement is $-H_0(kz)$ for some
$k\in K$. The size at such values is continuous in $kz$, by writing the
weight coordinates as finite means of continuous full weight coordinates.
`bounded_displacementSize` therefore supplies a uniform bound for all $g$
when $z$ ranges in a compact set. Applying `CutoffBoundsStatement` at
$t+q$ proves `finite_translatedTerm`. A single finite set of rational
cosets suffices for all $g=\delta x$ with $x$ in a given compact set and
all $z$ in the given compact set of conjugators.
