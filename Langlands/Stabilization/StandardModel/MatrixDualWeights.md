# Detecting weights on a complex torus chart

`MatrixDual.weights` compares the scheme adjoint weight equation with the
matrix equation at complex points. The group is affine and locally of finite
type over $\mathbb C$, the torus splits, and the representation is monic.
The chart identifies both the torus points and the values of characters.

`value` identifies the character evaluation in the affine definition with
rational character evaluation. Specializing the weight equation to the
identity base change gives `eigen`. By `act_matrix`, if $g$ is the matrix
of a torus point and $L$ the differential, then
$L(\operatorname{Ad}(g)Y)g=gL(Y)$. Thus a weight vector satisfies the
matrix equation. Conversely, cancellation of $g$ on the right and
injectivity of $L$ turn the matrix equation into a simultaneous eigenvector
equation on the Lie kernel.

To recover membership in the scheme weight space, use the internal direct
sum of those spaces for a split torus. `detect` decomposes the vector as
a finite sum. For any other weight, choose a point where its eigenvalue
differs from the prescribed one. Subtracting the action at that point from
scalar multiplication by the prescribed eigenvalue yields a zero sum with
one term in each summand. Independence kills each term, so the component
at the other weight vanishes. `separate` supplies the distinctness of the
eigenvalue functions by testing each exponent at a chart point with that
coordinate equal to $2$ and all other coordinates equal to $1$.
