# Normalized global Tate–Nakayama for anisotropic tori

`geometricCharacter` proves `GeometricCharacterStatement` by applying
`Adelic.tate` to each anisotropic torus $U$ over a number field $F$.
For $\Gamma=\operatorname{Gal}(\overline F/F)$ the group
$X_*(U_{\overline F})_\Gamma$ is finite, and there is a unique isomorphism
from this group to the locally constant first cohomology of `Adelic.Classes U`
whose graph on cocharacters is `Adelic.TateImage`.

Over a finite Galois splitting field $E$ with group $G$, anisotropy
forces $\sum_{g\in G}gx=0$ for each cocharacter $x$. Indeed the norm
extends to an absolute invariant. Consequently $|G|$ kills the
coinvariants of the finitely generated geometric lattice, giving
finiteness (`TateImageExists`).

Choose a normalized representative of `fundamentalClasses F E` and
idele lifts $b(g,t)$ of its values. The cocycle on $\Gamma$ is given
at $\sigma$, with $g=\sigma|_E$, by
$$
\prod_{t\in G} \operatorname{ideleValue}_E((gt)x,b(g,t)).
$$
`TateCocycle` obtains this formula by evaluating the norm-zero tensor
cocycle. It is locally constant because it factors through restriction.
`TateImageUnique` compares any two witnesses in a common compositum
using `tateCochainEnlarge`. This proves independence of the field,
representative and lifts. `TateMap` proves additivity and Galois
invariance, so the formula descends to coinvariants.

`TateBijective` reduces the kernel and image questions to finite
Tate–Nakayama. For the kernel, one enlarges the field to represent
the class witnessing a coboundary. For the image, one represents
the finite range of a locally constant cocycle at a single splitting
field through whose Galois group the cocycle factors. In both cases
injectivity of tensor evaluation allows the cohomological calculation
at that field. The resulting isomorphism has the required graph,
which determines it on every coinvariant class.
