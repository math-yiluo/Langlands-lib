# Domination of a radial extension by two ordinary truncations

Write $\Lambda_a$ for Arthur truncation at $T_p+av$ in relative rank one,
with positive ray speed $\omega_\alpha(v)$. The function `rayCoordinate`
is $u=(\omega_\alpha(H_0)-\omega_\alpha(T_p))/\omega_\alpha(v)$.
Consider the extension $F$ of `RaySection` obtained from $cf$ with
periodized correction $g-c$, where $g$ vanishes for $u>2$.

For disjoint minimal cutoff translates at the base, `rayExtension.blend`
expresses the value at each point $x$ as

$$
F(x)=c\Lambda_0 f(x)+z\big(\Lambda_2 f(x)-\Lambda_0 f(x)\big),
\qquad |z|\le B,
$$

where $B$ bounds $|g|$ on $[0,2]$. Indeed the two cutoff indicators
are given by $u>0$ and $u>2$. All three coset sums reduce to the same
single coset, possibly with zero summands. For its representative times
$x$, take $z=g(u)$ when $0<u\le 2$ and zero otherwise. The triangle
inequality gives the pointwise estimate in `rayExtension.bound`.

Suppose $f$ is locally bounded, measurable and rational-invariant, and
$g$ is continuous. `rayExtension.locallyBounded` proves the same three
properties for $F$. Measurability follows by the countable coset sum and
continuity of the weight coordinate. Local bounds come from the two
ordinary truncations. Rational invariance follows by reindexing the
periodization of the parabolic-invariant section.

`rayExtension.memLp` descends measurability to the norm-one quotient and
uses the pointwise estimate to prove square integrability if both ordinary
truncations are square integrable there. The proof does not require $f$
itself to be square integrable.
