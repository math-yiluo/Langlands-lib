# Finite support for the elliptic pair expansion

`pairExpansionFiniteSupport` proves `PairExpansionFiniteSupportStatement`.
It gives convergence of the series of individual terms in the Library
formulation of Labesse V.3.2 without a trace comparison or a special
prenorm assignment to rational elliptic classes.

## Choosing the representatives

Start with any representative system for the fixed character. Quotient
`SpecialData D` by stable conjugacy of the underlying points. The
identifications compose because two special cochains at the middle point
differ by an element of its stable subgroup. This also shows that two
points identified with a third point are identified with one another,
even if no auxiliary data were chosen at the third point.

`exists_system_common_base` chooses a single set of data in each quotient
class and carries each representative's character to those data. Equivalence
preserves ellipticity and the character match. Existence and uniqueness of
the representatives follow from those of the original system by composing
equivalences. Thus representatives above stably conjugate points now have
literally the same base. This choice is independent of both the test and
the averaging measure.

## Bounding individual contributions

A nonzero averaged orbital gives a nonzero pair term by positivity of the
stabilizer index. `exists_of_term_ne_zero` finds an adelic endpoint locally
admitting the given special prenorm and a central translate of that endpoint
in the topological support of the test. Compactness and
`specialFinitenessStatement` give a finite set of geometric points such
that every contributing base point is stably conjugate to one of them.

For each point of this finite set, the contributing representatives form
an empty set or have one common base. At that base, the finite index of the
class edge gives periodicity of the averaged test for the specified measure.
`Enlargement.Volume.finite_support` and the bracket theorem then bound the
matching characters with nonzero orbital by a finite set. Mapping these
characters to pairs and taking a finite union proves `finite_orbital_support`.

## Changing the system

Assume `SpecialMeasureStatement`. Sending each member of any other system
to its unique equivalent representative in the chosen system is injective.
`AdmissiblePair.orbital_eq` identifies their orbitals. The inverse image of
the finite orbital support is therefore finite. In either system the
support of the term, which divides the orbital by the stabilizer index,
is contained in that of the orbital. Finite support implies summability.
