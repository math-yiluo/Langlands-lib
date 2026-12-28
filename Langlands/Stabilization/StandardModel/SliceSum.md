# Expanding the twisted centralizer sum

This is the expansion on the translated torus for the centralizer comparison
of Arthur, *Unipotent Automorphic Representations: Global Motivation*, §8.
Use the notation of `SliceOrbits`, and let $X$ be the finite set of relevant
points in $sT$. For a transversal $R$ of relevant classes in $Hs$,
`SliceNormalizer.double_sum` rewrites `WeylExchange.sum G 1 R` as

$$
\frac1{|N/T|}\sum_{w\in N/T}\sum_{\substack{t\in X\\w(t)=t}}
  \operatorname{term}(P_t,w).
$$

Here $w(t)$ denotes conjugation by the chosen representative. The summand
is zero for singular $w$ and otherwise equals
$\epsilon_{P_t}(w)/|\det(w-1)|$. The positive roots $P_t$ are chosen for
$H_t^0$ in the fixed chart on $T$. A single linear form regular on all
nonzero weights of $T$ in $H$ gives the positive systems at every $t$,
since the tangent weights of the centralizers are a subset of those of $H$.

The intersection of the full centralizer with $H$ is $H_t$.
`centralFibre` uses exactly the normalizer representatives fixing $t$ to
supply a Weyl fibre of $H_t$, since $N_t=N_{H_t}(T)$. Its size is
$|\pi_0(N_t)|$, and `WeylRestriction.size_change` expresses it as the
component order of $H_t$ times the connected Weyl group order. This
cancels the stabilizer factor in `SliceNormalizer.reindex` from the
module `SliceOrbits`. Interchanging
the remaining finite sums gives the formula.
