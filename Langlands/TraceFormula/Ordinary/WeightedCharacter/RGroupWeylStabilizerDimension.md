# Dimension for the projective action on a semistandard Fourier fiber

`RGroup.WeylStabilizerDimensionStatement` concerns the Weyl comparisons of a
connected reductive group over a nonarchimedean local field. Use a maximal
split torus and semistandard data with the split-component measures,
compact pictures, modular normalizations and actual comparison families of
`WeylSectionComparisonData`. Choose an orbit index $t$, a representative $A$
in its orbit of discrete series and a compact lift for each relative Weyl
class carrying the Levi to itself.

The acting group is the subtype `InducingStabilizer` of classes whose lifts
fix the isomorphism class of $A$. Take a group structure on this subtype,
an invariant positive form on $A$, and a projective isometric action on the
normalized induction equipped with the resulting compact probability form.
Assume that each operator is a self-intertwining equivalence and that on
coefficient tensors this equivalence together with inverse pullback on the
smooth dual implements `stabilizerTerm` in the Fourier coordinates
`fiberTensors`. This term uses the comparison at the chosen lift followed
by transport back to $A$.

Then the operators indexed by any normalized section of the quotient by
the scalar subgroup are linearly independent. The order of this quotient
is the dimension of the span of all the projective operators.

This is an internal application of the induction dimension criterion.
The implementation hypothesis is precisely the part of the projective
action in `WeylCommutantStatement` which compares operators on a single
fiber. The assertion is independent of the choice of representatives of
the scalar quotient and does not require assuming that the operators span
the commutant.
