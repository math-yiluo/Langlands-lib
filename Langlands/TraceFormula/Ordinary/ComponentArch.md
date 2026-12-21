# Archimedean components and the comparison with continuous tests

Arthur, *A stable trace formula I*, §1, pp. 13–14 of the retained PDF,
uses compact support modulo the common central torus, the inverse central
character law and compact types. We combine the model in `ArchHecke` and
the quotient weights in `ArchQuotient` with the canonical rational point
topologies and character transport in `ComponentLocal`.

## Two descriptions of support

Let $H$ be a locally compact topological group and $Y$ a closed normal
subgroup. For any complex function $f$ on $H$, the following are equivalent.

* The image of the nonzero set is contained in a compact set in $H/Y$.
* There is a compact $C\subset H$ such that the topological support of $f$
  lies in $YC$.

For the forward implication, cover the compact set in the quotient by
the image of a compact set using `CentralCharacterTestSupport` in
`Ordinary.Nonarchimedean`. Normality identifies the saturation with $YC$.
This set is closed since $Y$ is closed and $C$ is compact. For the reverse
implication take the image of $C$. This proves
`compactModulo_iff_hasCompactSupportModulo` without any regularity of $f$.

Consequently both `finiteHecke` and `archHecke` have carriers in
`continuousTestSubmodule`, using local constancy or manifold smoothness
for continuity. On a multiple group the corresponding submodule is
`RationalTest.continuousFamily`. Its members are continuous on the tagged
union and a single compact set there bounds the topological supports modulo
the component centers. Indeed the index type is finite, so the result follows
from `exists_isCompact_componentSupport` of `Ordinary.Products`. Both
`heckeFinite` and `heckeArch` belong to this interface.

## Real reductive realizations

Take real reductive structures on the rational point groups of the components.
The finite-dimensional real algebras may vary with the component.
`heckeArch` gives the finite product topology on the corresponding Hecke
spaces, with the common character transported to the torus images.
`heckeArch_regular` gives smoothness in the exponential charts, compact
support modulo those images, and a finite-dimensional space containing
every two-sided translate by the maximal compact on each component.

For `schwartzArch` also supply real reductive structures on the actual
topological quotient groups by the torus images. These data give the quotient
spherical functions and Cartan lengths of `archQuotientSchwartz`, with
the mixed derivative growth conditions adapted from Knapp, *Representation
Theory of Semisimple Groups*, p. 450, definition before Proposition 12.16. Both
test models satisfy the character law on the tagged points. For a continuous
character, `heckeArch_dense_of` reduces continuous density to
`ArchCompactDensityStatement` and `ArchHeckeDensityStatement` by applying
`archQuotient_dense_of` on each component and taking the finite product.
There is no assumption of a choice of compact lifts or of componentwise
character continuity. The real reductive structures themselves are input
data here.
