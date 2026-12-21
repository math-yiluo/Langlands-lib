# Unitary classes and characters of compactly supported tests

Arthur, *A stable trace formula I. General expansions*, §3, pp. 39–40,
indexes (3.5) by irreducible unitary representations of the norm-one
adelic group. In (3.6) he identifies the fixed-central-character classes
by restriction to the norm-one group. This module provides the unitary
class space for a group $H$ and the character calculation on that group.
The intended specialization is $H=G(\mathbb A)^1$.

## Representations

A `UnitaryModel H` consists of a complex Hilbert space, an isometric
group representation with continuous orbit maps, and a
`TwistedDiscrete.PointedIrreducible` in this representation. Thus the
space of the irreducible is a nonzero closed invariant subspace with a
distinguished unit vector. This presentation lets an irreducible in an
induced space use the same Hilbert space and pointing as in the
multiplicity operator. One may also take the whole space of an irreducible
representation and any unit vector in it.

`UnitaryClass H` identifies models by surjective complex linear isometries
intertwining the restricted actions. Neither the ambient spaces nor the
unit vectors have to match. `ofModel_eq_iff` characterizes equality in
this quotient. `HasCharacter` means that the specified subgroup acts by
the given circle character. The property passes to the quotient. Its
uniqueness on a model follows by evaluating on the unit vector.

## Integrated traces

For a second-countable group with Borel measurable structure and a measure
finite on compact sets, `integrated` compresses the ambient action of
$f\in C_c(H,\mathbb C)$ to the irreducible space. `integrated_apply`
commutes the isometric inclusion with the Bochner integral to identify
this operator with

$$
 x\longmapsto \int_H f(g)\pi(g)x\,d\mu(g).
$$

Commuting an intertwining isometry with this integral proves
`integrated_conj`. The trace-class and trace invariance theorems of
`Langlands.Analysis.OperatorTraceIsometry` then give `Equivalent.trace`.
`UnitaryClass.character` evaluates the operator trace in a chosen model.
`ofModel_traceable_iff` transfers the trace-class condition `Traceable`
in both directions, and `character_ofModel` computes the same value in
any trace-class realization. A character interpretation requires this
condition. No trace-class conclusion for arbitrary continuous tests is
asserted.

For a central subgroup acting by $\chi$, `character_translate` gives the
factor $\chi(z)^{-1}$ on replacing $f(x)$ by $f(zx)$ with a left invariant
measure. `character_eq_of_project_eq` applies the descent of `CentralLift`
for compatible quotient measures. Two lifts with identical $\chi$-projection
have the same character value and equivalent trace-class conditions. These
are properties of the norm-one actions. The realization of the test as
an adelic extension and the spectral multiplicities are separate issues.
