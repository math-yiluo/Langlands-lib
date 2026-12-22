# Measurability of the orbit cutoffs

These are consequences of `OrbitCones.bijective_ker` and continuity of the
orbit weights of the adelic height. They provide the Borel functions needed
when integrating the orbit expansion of a translated truncation.

`continuous_fixedHeight` proves continuity of every real linear coordinate
of the fixed relative part of $H(x)-t$. The projection to all orbit weights
restricts to an isomorphism on the fixed relative space. Composing a linear
coordinate with its inverse gives a continuous functional on the finite
dimensional coordinate space. This argument needs no topology on the
ambient space of heights.

The strict inequalities defining weight and root tests now give open sets.
For the signed dual cutoff `measurable_dual`, one takes the finite product
of differences on comparable indices and zero otherwise. In
`measurable_shiftGamma` the second height reduces to $H(xz)-t$.
Measurability follows by right translation and finite products. Both
conclusions include the cast from integers to complex numbers, which is
measurable because the source is countable and discrete.
