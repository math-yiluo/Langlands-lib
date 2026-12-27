# Entry equations and dual numbers

This is the lifting direction of the comparison between the polynomial tangent space of `SigmaStatement` and the Lie kernel of a closed matrix representation.

`clear_coordinate` uses the adjugate identity for an invertible matrix. After multiplication by its determinant every entry or inverse entry is an ordinary entry polynomial. By polynomial induction `clear` obtains an entry polynomial and a single power of the determinant for each polynomial in the two kinds of entries. The identity holds over every complex algebra, in particular over the complex numbers and the dual numbers with the same polynomial and exponent.

For $Y$ satisfying `Tangent H Y`, every entry polynomial vanishing on $H$ vanishes at $1+\varepsilon Y$. The constant term comes from the identity in $H$ and the linear term is precisely the test in `Tangent`. `eval_unit` and `eval_unit_zero` implement this using polynomial substitution and extraction of the dual number coefficients.

`lift` applies these facts to every equation of the closed representation. Its determinant factor is a unit, so the equations themselves vanish on the dual number matrix. The image criterion for closed representations gives a point above it. By monicity the reduction of this point is the identity, so `lift_kernel` obtains a Lie kernel element mapping to $Y$ under the differential.
