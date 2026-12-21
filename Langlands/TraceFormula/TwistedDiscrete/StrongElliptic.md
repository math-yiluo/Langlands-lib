# Strong derivatives and smooth coefficient eigenrows

This is a Hilbert space argument for passing from invariant subspaces of the elliptic operator to the coefficient formulation of the spectral expansion. Its motivation is the scalar action of the shifted sum of squares in Müller–Wakatsuki, Theorem 11.1, just before (11.1). The proof works with an arbitrary finite list of real directions. It needs no ellipticity assumption on the list.

`ellipticVector` is the vector expression $D y = y-\sum_i d\pi(X_i)^2y$ for a representation of the infinite factor. `smoothDomain` is the subspace of vectors with smooth orbit map. On this domain `ellipticValue_moving` differentiates a coefficient $a\mapsto \ell(\pi(a)y)$ for a continuous linear form $\ell$. The chain rule moves the form past each derivative and the group law computes the derivative of a translate.

Suppose $j$ is an isometric linear embedding intertwining the infinite action with the restriction of a norm-preserving adelic representation $\rho$. For any ambient vector $v$ one has

$$
\langle j y,\rho(a)v\rangle = \overline{\langle v,j\pi(a^{-1})y\rangle}.
$$

`ellipticValue_row` applies `orbitD_twice_star` to this identity. For smooth $y$ the left side is smooth and its shifted sum of squares at the identity is $\langle j D y,v\rangle$. No smoothness of $v$ is required.

`le_smoothEigenblocks` restricts $D$ to any finite-dimensional subspace of smooth vectors preserved by $D$. Linearity follows from differentiation on smooth vectors. The two coefficient calculations with $v=jx$ for smooth $x$ give symmetry. The finite-dimensional spectral theorem therefore expresses every vector of the subspace as a finite sum of eigenvectors. An eigenvector with eigenvalue $s$ maps to a smooth coefficient row with scalar $\overline{s}$ because the first slot is conjugate-linear. This proves algebraic span containment. It does not assume or establish that such invariant subspaces are dense.
