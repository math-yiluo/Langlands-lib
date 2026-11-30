# Integral conjugacy and the ordinary coset condition

`isTwistedCosetCondition_integral` takes a local subring `O` of a
commutative ring `F` and an element `γ ∈ GL_n(O)` whose characteristic
polynomial over `O` is separable. If `x⁻¹ γ x ∈ GL_n(O)`, then
`x ∈ Z(γ) GL_n(O)`.

The residue of each integral matrix with that characteristic polynomial
has a cyclic vector by `regularCyclicBasis`. Lifting the vector gives a
cyclic-basis matrix over `O` with unit determinant; this is the Library
lemma `exists_isUnit_cyclicBasisMatrix_of_residue` of
[the unit-discriminant coset proof](UnitDiscriminantCosetProof.md). Thus
`exists_integral_conjugator` constructs a conjugator `z ∈ GL_n(O)` between
`γ` and `x⁻¹ γ x` using their cyclic bases. The element `x z⁻¹` commutes
with `γ`, giving the required coset. This derives the ordinary coset
condition from cyclic bases and the local-ring unit criterion.
[Cyclic bases](../BaseChange/RegularCyclicBasis.md)
