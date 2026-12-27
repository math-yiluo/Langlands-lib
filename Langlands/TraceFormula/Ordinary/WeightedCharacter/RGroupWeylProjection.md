# A smooth projection along part of a varying range

`RGroup.WeylProjectionStatement` concerns a smooth family $Q(t)$ of complex-linear endomorphisms of a finite-dimensional complex normed space $X$. The parameters vary in an open neighborhood $U$ of the origin in a real normed space. Smoothness uses real derivatives.

On some open neighborhood $W\subseteq U$ of zero there is a smooth family of complex-linear projections $P(t)$ satisfying
\[
 \ker P(t)\subseteq\operatorname{im} Q(t),\qquad
 \dim_{\mathbb C}\ker P(t)=\dim_{\mathbb C}\operatorname{im} Q(0).
\]
The rank of $Q$ is allowed to increase away from zero.

The construction combines a splitting of $Q(0)$ with smooth inversion near the identity. It is useful when $Q(t)$ is a product of spectral factors annihilated by all the rows $F_i(t)$ in `WeylSelectionStatement`. In this case $a-P(t)a$ is killed by every row. If the dimension of their common kernel is at most the rank of $Q(0)$, the kernel of $P(t)$ equals that common kernel, as needed at parameters with distinct eigenvalues.
