# Real structures and the rational duality

Let $A$ be an invertible symmetric or alternating matrix fixed under
conjugation $\sigma$. Suppose $\phi$ is the geometric duality characterized
by $\phi(X) A X^t=A$ in the coordinates of `SpecialPrenormSL`. This
equation determines the image uniquely. Transposing it and using symmetry
or skew symmetry gives $X A\phi(X)^t=A$. Thus $\phi$ acts as an involution.
Applying $\sigma$ to the defining equation shows that $\phi$ commutes with
entrywise conjugation.

For `unitary_form`, the identity element of the Galois group acts through
the canonical comparison of special linear models. For $\sigma$ the
comparison is followed by $\phi$. The matrix of the image $Y$ satisfies
$Y A \sigma(X)^t=A$. Applying $\sigma$ and transposing shows that the same
operation sends $Y$ to $X$. These two cases exhaust the Galois group.
`real_form` descends the group with this action.

For `rational_duality`, the same uniqueness argument identifies the matrix
of the Galois conjugate with $\sigma(\phi(X))$. The commutation above
therefore gives equivariance of the geometric duality transported back
along the chart. `descend_twist` realizes it as a scheme automorphism over
the reals.
