# Matrix powers and the identity component

Suppose all eigenvalues of a complex invertible matrix and its inverse
lie in a multiplicative group admitting compatible logarithms.
`powers` applies `ExponentialPolynomials.interpolate` to coordinate
projections and standard basis vectors to interpolate all entries of
the natural powers simultaneously.

`interpolating_curve` interpolates the inverse powers in the same space.
Both matrix products equal the identity on the natural numbers.
The entries of their differences from the identity are exponential
polynomials, so they vanish everywhere. This gives a continuous map
from the complex plane to the general linear group taking zero to
the identity and one to the given matrix.

Induction on a multivariate polynomial shows that its evaluation
along the map also belongs to this space. Consequently every
equation of an algebraic subgroup containing the matrix holds on
the full image. In `mem_neutral`, connectedness of the plane puts the given matrix
in the identity component of that subgroup.
