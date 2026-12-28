# Normalizer of a torus translate

This module constructs the finite normalizer set used on the twisted side
of the centralizer comparison in Arthur, *Unipotent Automorphic
Representations: Global Motivation*, §8. Let $H=G^0$, let $s\in G$ have
finite order, and take a maximal torus $T$ in $H_s^0$. The subgroup $N$
defined by `group` consists of elements of $H$ normalizing $T$ and preserving
$sT$ by conjugation. For $t\in sT$ the stabilizer $N_t$ equals $N_{H_t}(T)$,
since preserving the translate reduces to taking one point into it.

If $s^k=1$, a conjugate $sa\in sT$ satisfies $a^k=1$. This gives a finite
orbit by the power map on the torus. Continuity and connectedness then
force $N^0$ to centralize $s$. For reductive $G$, the connected normalizer
bound in $H_s$ gives $N^0\subseteq T$, and connectedness of the torus gives
the reverse inclusion.

`positive` multiplies the orbit size by the component order of $N_s$ to
obtain the component order of $N$. The former order is positive by
algebraicity of $N_{H_s}(T)$. Thus the component group of $N$ is finite.
`enumeration` supplies a Weyl fibre on $N$ with torus $T$, hence a finite
system of representatives for $N/T$ and matrices for their actions on
characters of $T$.
