# Induction on the norm-one groups of nested Levis

This construction implements the central translation step preceding (3.14)
in Arthur, *A Stable Trace Formula I*, §3, pp. 46–47. It uses the common
adelic centre of a Levi system and the section identities of
`InducingSections` to produce the operator family required by
`InductionSystem`.

Fix a Levi $N$ and global labels at radius $t$. For every $M\le N$, every
unrestricted discrete label of $M$ at that radius and every relative twist,
`SectionFamily` takes a section model for the map $M(\mathbb A)^1\to
N(\mathbb A)^1$ induced by the inclusion. It takes the corresponding
bounded weight and assumes trace class for the integrated action on
norm-one Hecke tests. Parabolic construction of the models and analytic
estimates proving trace class remain external to this construction. The
subgroup used to form the compact central quotient of $N$ must consist of
principal points.

`family` uses the Haar measure of the discrete component of $N$. It
restricts the integrated action to the norm-one test submodule. To translate
by a central element $z$, `map_centralRestriction` identifies the image of
its pullback to $M$ with $z$. The inducing label has a scalar action of this
pullback, so `action_translate` gives the inverse character required in
`CentralInduction`. `system` assembles these families for all $M\le N$.

`selected_central` identifies the action of the central kernel with the
specified character for a label in the central support. The compatible
quotient measure of the discrete component is available on this central
datum by the defining equality `GlobalLabels.central`. Thus `fixed` applies
quotient integration and left invariance of the projected lift to show that
the image of each level operator lies in the fixed vectors of the outside
compact subgroup of $N$.
