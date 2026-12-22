# Restriction of imaginary parameters through an intermediate Levi

For $M\subseteq K\subseteq N$ the change of variables on p. 49 of
Arthur, *A stable trace formula I. General expansions and asymptotic
formulae*, §3, projects the imaginary twists for $M$ relative to $N$
onto the twists for $M$ relative to $K$. This module gives that map on
the character model of `RelativeTwists`.

`betweenPlaces` inserts the local points of $M$ into the adelic group,
maps to $K$ by the represented inclusion, and projects back to the
places in the level. Naturality of the point maps and the common set of
places show that extension by one recovers the adelic image. Composition
follows from the functoriality of the represented inclusions. Therefore
$M_V\cap K_V^Z$ is the inverse image of $K_V^Z$ and is contained in
$M_V\cap N_V^Z$. The map `relativeMap` takes the latter group into
$K_V\cap N_V^Z$.

The inclusion of the two relative height images gives a continuous
restriction homomorphism `restrictTwist` by Pontryagin duality. It acts
by restriction of the characters of the inducing groups and composes
along chains. Any twist pulled back from $K$ via `relativeMap` is trivial
on the smaller relative domain. Hence multiplying by such a twist does
not alter the projected parameter. No splitting or disintegration of
Haar measure is required for these properties.
