# Spectral gap on the kernel of the Jacquet evaluations

`RGroup.WeylJacquetGapStatement` transfers a bound on central exponents to
compact fixed vectors. Let $z$ be central in $M$ and satisfy the Iwahori
contraction conditions for $K,N,M,\bar N$. For a smooth complex representation
$\pi$ of $G$ and a positive character $\delta$ of $M$, write $\sigma$ for the
Jacquet quotient by $N$ twisted by $\delta^{-1/2}$. Assume $\sigma$ is
admissible. On the $K$-fixed vectors take
$$T=\delta(z)^{-1/2}e_K\pi(z).$$

Suppose a finite family of nonzero $M$-maps $f_i$ from $\sigma$ to irreducible
targets has pairwise distinct scalar values $\mu_i$ of $z$ on those targets,
all of modulus one. Assume that the sum of generalized unitary weight spaces
of $\sigma$ for $n\mapsto z^n$ has module length at most the number of targets.
Here the length is taken over the group algebra of $M$. Suppose also that
for every central exponent $\chi$ of $\sigma$, if $|\chi(z)|\ne 1$ then
$|\chi(z)|\le\rho$, with $0\le\rho<1$.

Write $F_i$ for $f_i$ composed with the Jacquet quotient on fixed vectors.
Then $F_iT=\mu_i F_i$, and every eigenvalue of $T$ on the common kernel
has modulus at most $\rho$.

This is an internal criterion for the gap hypothesis in Weyl row selection.
It combines the compression identity for Iwahori contraction, central exponent
detection on admissible modules and the length criterion for the product
decomposition of the unitary weight part. The length and central bounds are
hypotheses, so the criterion can be applied pointwise in a family when those
bounds are known uniformly.
