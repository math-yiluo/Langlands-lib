# Reduction of auxiliary spherical moments to local algebra

`AuxiliarySphericalMomentsReductionStatement` is the following internal
implication in a common universe. Assume `ReductiveCornerFiniteTypeStatement`
and `SplitSphericalCharacterUnboundedStatement` from
`Langlands.Representation.Hecke.SphericalCharacterBound`. These assert finite
algebra generation of all reductive compact open Hecke corners over
nonarchimedean local fields and the absence of characters bounded in the trace
square norm for the mass-one hyperspecial corners of nontrivial split simply
connected groups.

The conclusion is `AuxiliarySphericalMomentsStatement` from
[TamagawaSphericalComparison](TamagawaSphericalComparison.md). For a simply
connected non-quasi-split group over a number field, infinitely many finite
place groups admit a normalized compact open corner and an element of $L^1$
norm at most one with the required Laurent moments for its adjoint product.

The rationale for this reduction is that a maximal torus can be split by a
finite Galois extension, and there are split places away from any prescribed
finite set. At such places a good integral model supplies a commutative
hyperspecial corner where the two local properties give a spectral criterion
for the moments. Both local properties are premises of the implication.
