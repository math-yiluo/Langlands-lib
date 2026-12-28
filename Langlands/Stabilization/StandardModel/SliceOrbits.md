# Conjugacy on the translated torus

This module establishes the orbit multiplicities for the translated torus
in the comparison of Arthur, *Unipotent Automorphic Representations: Global
Motivation*, §8. Keep $H=G^0$, $T\subset H_s^0$ maximal and $N$ the
normalizer of the translate $sT$ as in `SliceNormalizer`.

The torus $T$ stays maximal in $H_t^0$ at each $t=sa\in sT$. Indeed a
torus containing $T$ and centralizing $t$ centralizes $a$, hence also $s$.
For torsion $t,u\in sT$ conjugate under $H$, a conjugator transports $T$
to a maximal torus at $u$. Conjugacy of maximal tori in the full reductive
centralizer permits a correction in $H_u^0$ that brings the torus back to
$T$. The resulting conjugator belongs to $N$.

`slice` takes the finite set of $t\in sT$ for which the full centralizer
has finite center. The common specialization result `ComponentSlice.overlap`
ensures this set meets every relevant $H$-class in $Hs$. The intersection
with a class through $t$ is exactly its $N$-orbit. Its cardinal times
$|\pi_0(N_t)|$ is $|\pi_0(N)|$, as $N^0=T$ centralizes $t$. The general
finite regrouping lemma `WeylTorusSum.reindex` then replaces the transversal
by this finite set with weight $|\pi_0(N_t)|/|\pi_0(N)|$.
