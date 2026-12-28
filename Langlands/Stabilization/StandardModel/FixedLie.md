# Finite automorphisms with central fixed space

This is a Lie algebra argument for the regular torus used in Arthur,
*Unipotent Automorphic Representations: Global Motivation*, §8, pp. 60–64.
Let $L$ be a finite-dimensional complex Lie algebra whose Killing radical
is central, and let $f^k=1$ for a Lie automorphism $f$ and $k>0$. If every
fixed vector is central then every vector is central (`FixedLie.abelian`).

The polynomial $X^k-1$ is squarefree, so the eigenspaces span $L$.
The proof proceeds in descending order of the orders of the eigenvalues.
These orders divide $k$. Suppose $fX=aX$ and the higher orders are already
known to give central vectors. On an eigenvector of eigenvalue $b$, the
$i$-th power of $\operatorname{ad}X$ gives a vector of eigenvalue $a^i b$
or zero. By `CyclicGrades.orbit`, before $i$ reaches the order of $a$
such a vector must be central, since the corresponding scalar is either
$1$ or has higher order. Thus $\operatorname{ad}X$ is nilpotent.

For $fY=bY$ the Killing pairing with $X$ vanishes if $ab\ne1$, by
invariance. When $ab=1$, $[X,Y]$ is fixed and therefore central. The two
adjoint operators commute, so their product is nilpotent and has trace
zero. This places $X$ in the Killing radical and proves centrality, closing
the induction.
