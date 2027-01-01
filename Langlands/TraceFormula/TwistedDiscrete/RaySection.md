# Radial modifications of an automorphic function in a rank-one end

This construction implements a change of the minimal constant term by
periodization. Let $T_p$ be the initial truncation parameter, $v$ the ray
direction and $\omega_\alpha$ a fundamental weight. Write

$$
u(x)=\frac{\omega_\alpha(H_0(x))-\omega_\alpha(T_p)}{\omega_\alpha(v)}.
$$

`raySection` multiplies the minimal cutoff kernel of $f$ by $r(u(x))$.
`rayExtension` adds the rational periodization of this section to $cf$.
The formula is pointwise and allows arbitrary scalar functions $r$.

For locally bounded invariant $f$, the minimal height and the cutoff
kernel are invariant under the rational parabolic and the adelic radical.
Consequently `raySection.isMinimal` gives the support and invariances of
`IsMinimalTailSection`. Under the disjoint cutoff hypothesis,
`rayExtension.sub_mul` reduces the coset sums at each point to the same
single coset, with zero allowed. The extension for $(c,s)$ minus $c$
times the extension for $(1,r)$ is precisely the periodization of the
section with multiplier $s-cr$.

On the high region, `rayExtension.constantTerm` uses the identity coset
calculation along the entire unipotent orbit. The correction is constant
on this orbit. Integrability of the original term and normalization of the
radical quotient therefore give $(c+r(u(x)))f_P(x)$ for the new constant
term. In relative rank one with positive weight speed,
`constantTerm_boundary` evaluates this formula at `rankOneBoundaryPoint`
using the coordinate and cutoff identities from `RankOneSplitIntegral`.
The construction alone does not assert square integrability or smoothness
of the extension.
