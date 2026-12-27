# The toral subgroup and the derived cover

This is an internal construction from `TorusResolution`. Write $I$ for the
group being resolved, $C_I$ for the simply connected cover of the derived
group of $I^\circ$, and $S_{\rm sc}$ for its chosen maximal torus. The
commutative group scheme `toralPart` is the full kernel of the quotient
$v:T\to V$. It need not be connected.

`toralPart_range` computes the image in the ambient group as the intersection
of the image of $T$ with the prescribed toral centralizer. The containment
in the resolution makes this intersection equal to the centralizer itself.
The result factors the inclusion through $I$, giving `toralPartι`, a closed
immersion since the composite with the embedding of $I$ is closed.
`range_toralPartι` identifies its image in $I$ with the centralizer of the
image of $S_{\rm sc}$. In particular it contains the center of $I$.

`toralPart_comap_derived` computes the inverse image under `derivedMap`
from $C_I$ to $I$, as an equality of subgroup functors. Pulling the
centralizer through the derived group inclusion and then the central isogeny
reduces it to the centralizer of $S_{\rm sc}$ in $C_I$. This equals
$S_{\rm sc}$ by `maximalTorusCentralizer`.

Finally `derivedTorus` maps $S_{\rm sc}$ to the kernel of $v$ by lifting
its composite into $T$ using the complex relation. `derivedTorus_comp`
verifies the square in $I$ after composing with its embedding into the
ambient group. The lift works also when the covering torus maps with a
nontrivial kernel.
