# Smooth projection from a spectral gap

`RGroup.WeylGapProjectionStatement` starts with a smooth family $Q(t)$ of complex-linear endomorphisms of a finite-dimensional complex normed space $X$. The domain of smoothness is an open neighborhood $U$ of the origin in a real normed space. For $t\in U$ let $S(t)$ be a complex subspace containing the range of $Q(t)$. This ensures that $S(t)$ is invariant under $Q(t)$.

Suppose zero lies in the closure of a set $\Omega$. On $U\cap\Omega$ assume that all $S(t)$ have the same dimension $k$ and that every eigenvalue of $Q(t)$ on $S(t)$ has absolute value at least a fixed $\delta>0$.

There is an open neighborhood $W\subseteq U$ of zero and a smooth family of complex-linear projections $P(t)$ on $W$ such that
\[
 \ker P(t)\subseteq S(t) \quad(t\in W),\qquad
 \ker P(t)=S(t) \quad(t\in W\cap\Omega).
\]
No continuity of the subspaces is assumed. It suffices that $\Omega$ approach the origin.

This criterion uses the continuity of spectral clusters with multiplicity in `Langlands.LinearAlgebra.MatrixSpectralClustering` to bound the rank of $Q(0)$ from below by $k$. It then uses `WeylProjectionStatement` to move a kernel of this initial rank. In interpolation problems $S(t)$ may be the common kernel of the spectral rows and $\Omega$ the locus of distinct eigenvalues of the operator used to define the rows.
