# Proportionality for integration over central fibres on adelic subgroups

`CentralSequence.exists_smul_integrates` is an auxiliary consequence of Haar
uniqueness. Let $B\to H$ be a central extension by a torus $K$, and let $S$
be the inverse image of a closed subgroup $T$ of $H(\mathbb A)$. Given Haar
measures on $K(\mathbb A)$, $S$ and $T$, there is a nonnegative real scalar
by which one can multiply the measure of $S$ to obtain the integration
identity `CentralSequence.Integrates`.

For each point of the adelic image, choose a lift and translate the kernel
measure along it. Extend this family by the zero measure outside the image.
Integrating a test function on a fibre agrees with any `Average` of that
function. In particular `CentralSequence.exists_average` applied to indicators
proves measurability of the family, without requiring a measurable choice of
lifts. Integrating the family against the measure of $T$ gives a measure on
$B(\mathbb A)$ supported on $S$. It satisfies the integration identity by the
formula for integration against `Measure.bind`.

For compact $C$, only the compact intersection of its image with $T$
contributes. The mass of each fibre in $C$ is bounded by the kernel mass of
the preimage of $CC^{-1}$, which is finite by closed embedding. Pull back
the resulting measure to $S$. Left translation on $S$ commutes with kernel
averaging by centrality and translates the average by the image in $T$.
Thus this measure is left invariant. Haar uniqueness on the second countable
locally compact group $S$ gives the asserted proportionality.
