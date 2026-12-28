# Lifting Jacquet evaluations on compact fixed vectors

`RGroup.WeylJacquetLiftStatement` concerns a smooth complex representation
$\pi$ of a topological group $G$, a compact open subgroup $K$ with
$\dim \pi^K<\infty$, and subgroups $N,M,\bar N$ admitting an Iwahori
contraction for $K$. Assume $M$ is closed and normalizes $N$. Twist the
$N$-coinvariants by the inverse square root of a positive character of $M$
with open kernel to form the normalized Jacquet representation $\sigma$.
Write $q$ for the quotient map restricted to $\pi^K$ and $L=K\cap M$.

For a nonzero intertwiner $f$ from $\sigma$ to an irreducible $M$-representation
$\tau$, the image of $fq$ is exactly $\tau^L$. If $g$ is another such map
with target $\upsilon$, and there is no equivalence $e:\tau\simeq\upsilon$
with $g=ef$ on the full coinvariants, then all pairs in
$\tau^L\times\upsilon^L$ can be prescribed simultaneously as $(fqx,gqx)$.
This includes the case of equivalent targets with distinct quotient kernels.

This internal lemma supplies the individual and paired surjectivity needed
in Weyl row selection. Its ingredients are the kernel criterion for two
simple quotients, averaging over $L$, triviality of the positive character
there, and `Jacquet.fixedJacquetMap_surjective_of_iwahoriContraction`.
