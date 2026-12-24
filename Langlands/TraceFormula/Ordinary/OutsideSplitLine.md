# The level Hecke character on a line

The outside Satake description uses an algebra character on the Hecke
algebra with level volume one. This page gives the elementary construction
for one-dimensional representations from `Shimura.LevelHeckeAlgebra`,
as used for the split torus in the spectral expansion of Arthur,
*A stable trace formula I*, §3.

For a multiplicative character \(\psi\) trivial on \(U\), `lineAction`
acts on \(\mathbb C\) by multiplication. The vector \(1\) is fixed by \(U\)
and generates the fixed space. Applying a Hecke element to \(1\) and
taking its coordinate gives a linear functional. Linearity of the Hecke
action in the vector shows that each fixed vector is multiplied by this
coordinate. The unit and composition laws then give the algebra homomorphism
`lineCharacter`. Restriction to a subgroup gives `line_hasAway`, the
`HasAwayHeckeCharacter` assertion on the whole line.

If \(g\) centralizes the compact open level, the orbit of \(gU\) under
\(U\) is a singleton. Consequently the double-coset element is the delta
function at \(gU\). Expanding the action by the Frobenius reciprocity
map gives `lineCharacter_doubleCoset`, with value \(\psi(g)\). This
centralizer hypothesis holds for all elements of an abelian group.
