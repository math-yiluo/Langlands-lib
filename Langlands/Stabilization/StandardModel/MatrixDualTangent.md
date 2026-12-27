# Image of the differential of a closed matrix representation

`MatrixDual.tangent` shows that each Lie kernel vector defines a matrix tangent vector. Rename the variables of a polynomial equation of the matrix group to the entry coordinates of the general linear group. By `MatrixRepresentation.eval_eq_zero_of_rational`, vanishing on all complex points of the connected reductive group implies vanishing on all its dual number points. For a point of the Lie kernel the resulting matrix is $1+\varepsilon Y$ with $Y$ its differential. Taking the coefficient of $\varepsilon$ gives the required first-order equation.

`MatrixDual.range` combines this implication with `MatrixDual.lift_kernel` to identify the image exactly. `MatrixDual.injective` uses injectivity of `tangentMatrix` for a monomorphism.
