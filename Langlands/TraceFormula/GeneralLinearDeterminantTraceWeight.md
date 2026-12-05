# The determinant character on the general-linear trace quotient

For a finite-order Hecke character \(\chi\) of a number field \(F\),
`adelicUnitaryDeterminant` is the continuous circle-valued character
\(\chi\circ\det\) on the adelic points of the group scheme \(\mathrm{GL}_n\).
Its complex value agrees with determinant evaluation in matrix coordinates.

The character is trivial on principal rational points and on the positive
split torus in the quotient. Indeed, the positive split torus is connected
in logarithmic coordinates, and the finite-order character is locally
constant. On the adelic radical of a proper rational parabolic, the
algebraic determinant takes the value \(1\) because its restriction to the
represented unipotent radical is the trivial character.

`GeneralLinearDeterminantTraceWeightStatement` records these triviality
properties and supplies the quotient weight and continuous linear
multiplier with their pointwise and almost-everywhere representative
formulas. Its proof uses the central split torus with injective
finite-index character restriction to apply the unitary quotient
character multiplier.
`generalLinearNormKernelDeterminantTraceWeight` gives this data for a Hecke
character with kernel equal to the idele-class norm image, using its finite
order. The extension and base field may have independent universes.

This realizes the weight \(\kappa\circ\det\) in the spectral comparison of
Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, §8.10.
