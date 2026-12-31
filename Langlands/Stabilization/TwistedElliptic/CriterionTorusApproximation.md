# Simultaneous approximation of maximal tori

`SimultaneousTorusApproximationStatement` concerns a connected reductive group
$G$ over a number field $F$. Prescribe a maximal torus in $G_{F_v}$ at every
infinite place and at any finite set of finite places. There is a maximal
$F$-torus in $G$ whose extensions to these completions are isomorphic to the
prescribed tori as commutative group schemes. The conclusion records only
isomorphism classes.

This is a simultaneous version of the Lie algebra argument in
`Langlands.GroupScheme.Rational.NumberFieldAnisotropicMaximalTorusProof`.
Its intended use in the discrepancy lifting step of Labesse, *Stable twisted
trace formula, elliptic terms* (2004), IV.2.2, pp. 513–515, is to arrange
local conditions on a single global cocharacter lattice. The approximation
result is derived here.

## Proof

Choose finite linear coordinates on the Lie algebra of $G$. For each of the
specified tori, `open_vectors` applies
`Lie.exists_open_identityComponent_elementCentralizer_conjugate` over the
completion. On a nonempty open set of coordinates the identity component of
the centralizer is conjugate to that torus. Naturality of the coordinates,
base change for the Lie element centralizer and the base change isomorphism
for identity components identify this local construction on a rational vector
with the extension of its global connected centralizer.

`simultaneousTorusApproximation` applies
`Global.exists_numberField_vector_mem_open` to obtain one rational vector in
all the local open sets. Its centralizer is a closed affine subgroup of
finite type and is smooth by Cartier's theorem in characteristic zero. At one
infinite place the preceding calculation shows that the identity component
is a torus and that its inclusion is maximal after scalar extension. Both
properties descend to $F$. The same calculation at each prescribed place
supplies the required isomorphism there.
