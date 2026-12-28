# Multiplicities of torus representatives

This is an orbit count for the centralizer comparison in Arthur,
*Unipotent Automorphic Representations: Global Motivation*, §8. Write
$H=G^0$ and let $T$ be the maximal torus in the chosen Weyl data.

For a subgroup $A$ whose identity component centralizes $t$, the $A^0$-orbits
inside the $A$-conjugacy class of $t$ are singletons. `cardinal` applies
`OrbitCount.count` with one conjugator per point. It obtains the cardinal of
the class times the component order of $A_t$ as the component order of $A$.

In the reductive case, the identity component of $N_H(T)$ is $T$. Indeed,
it centralizes $T$, so the connected centralizer bound gives the reverse
inclusion. For any subgroup of the normalizer in $G$ with identity component
$T$, `count_eq` identifies its components with the chosen Weyl representatives
it contains. Taking $A=N_H(T)$ and $t\in T$ therefore gives `regular_count`.
The number of distinct points of $A\cdot t$ times the number of representatives
in $H_t$ equals the number in $H$.

For torsion $t,u\in T$ conjugate under $H$, `conjugate` proves $u\in A\cdot t$.
The original conjugator takes $T$ to a maximal torus in the centralizer of $u$.
Conjugacy of maximal tori in that reductive centralizer allows an adjustment
by its identity component. This adjustment fixes $u$ and puts the composite
conjugator in $N_H(T)$.
