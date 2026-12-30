# Matrix coordinates and automorphisms of the geometric group

The geometric model for `SpecialPrenormRealizationStatement` is the
special linear group scheme in four variables. The homomorphism `coord`
evaluates its four-by-four matrix of global sections using the canonical
isomorphism from the global sections of the field spectrum to the field.
The points equivalence for `SpecialLinear.groupScheme` gives injectivity
and identifies the image with the determinant-one matrices.

The special linear base change isomorphism preserves the entries of every
relative point. For the pullback of a section by the spectrum of a field
automorphism, the projection to the original model is the section
precomposed with this spectrum map. Naturality of the global sections
isomorphism gives the entrywise action in `coord_baseChange`.

The contragredient isomorphism takes the transpose of the inverse matrix
on global sections, so it does the same in these coordinates. Over an
algebraically closed field any invertible four-by-four matrix $A$ can be
multiplied by a fourth root of $\det(A)^{-1}$ to give a special linear
point. Its inner automorphism is conjugation by $A$. Composing this
automorphism with the contragredient gives an automorphism $\phi$ satisfying
$\phi(X) A X^t=A$ on matrices. This supplies the two geometric dualities
used for unitary descent.
