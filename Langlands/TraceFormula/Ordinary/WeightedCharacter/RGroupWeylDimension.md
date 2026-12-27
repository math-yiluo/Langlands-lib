# A dimension criterion for the projective Weyl action

`WeylDimensionStatement` gives a sufficient condition for the dimension hypothesis of `WeylBasisStatement`. Write $A$ for a projective Weyl action of a finite group $W$ on a nonzero complex normed space $E$, $W_0$ for its scalar subgroup and $R=W/W_0$. Fix a linear evaluation $e:E\to Z$ and a linear map $J:X\to E$ from a finite dimensional space, with $eJ$ nonzero.

Use the eigenvector rows of `WeylExponentialSelectionStatement` on $X$. Thus $T$ is smooth near zero in a finite dimensional real parameter space, the continuous rows $F_i$ have finite dimensional complex targets, and
$$
F_i(t)T(t)=a_i\exp(\mathrm i b_i(t))F_i(t).
$$
The phases $a_i$ have modulus one and every real form $b_i$ is strictly largest somewhere among the finitely many indexed forms. Wherever the eigenvalues are distinct, each row is onto and every eigenvalue of $T$ on the common kernel has modulus at most a fixed $\rho<1$.

An index $\operatorname{tag}(w)$ is supplied for each $w\in W$, and a subset $B$ of all indices has preimage $W_0$. The rows $F_{\operatorname{tag}(w)}(0)$ and $eA(w)J$ have the same kernel. At zero assume that each pair consisting of a row in $B$ and one outside $B$ is jointly onto. There is no pair hypothesis within either part.

The conclusion gives an $x\in X$ with $eJx\ne0$ and $eA(w)Jx=0$ for every $w\notin W_0$. The operators for any normalized representatives of $R$ are linearly independent, and the dimension of the span of all $A(w)$ is $|R|$.

This is an internal reduction. The separation of one class comes from simultaneous row selection, while projective multiplication and `QuotientStatement` transfer the separation to all classes. The criterion assumes the finite dimensional data and their compatibility with evaluation.
