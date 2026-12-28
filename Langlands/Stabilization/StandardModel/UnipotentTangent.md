# Tangents to an algebraic unipotent subgroup

In a fixed dimension every nilpotent matrix vanishes to the power
given by the dimension, by Cayley–Hamilton. The set of such matrices
is closed. For a tangent vector to an algebraic unipotent group, the
difference quotients of the exponential curve are nilpotent, so their
limit is nilpotent too.

Conversely, if the tangent space is zero, the group is trivial. The
only possible eigenvalue of a unipotent element is one by `covered`, and the same
holds for its inverse in the group. Apply the matrix interpolation
construction with the trivial group of frequencies. The curve has
differentiable entries since exponential polynomials are differentiable.
Translate any point of the curve back to the identity. The derivative
there is tangent, so the original derivative vanishes at every point.
The curve is constant, proving the claim.

Suppose an algebraic group \(H\) normalizes the unipotent group. For
a tangent matrix \(X\) of the latter, all its \(H\)-conjugates are
again tangent. By Engel's theorem they lower the common filtration
given by the lower central series. Thus \(hX\) is nilpotent for every
\(h\in H\) by `LoweringMatrices.nilpotent_mul`. Differentiating the
vanishing trace along an exponential curve in \(H\) proves trace
orthogonality to every tangent matrix of \(H\).
