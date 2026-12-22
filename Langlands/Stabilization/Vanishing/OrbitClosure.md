# A finite range for all the orbit sums

In Arthur, *A stable trace formula I. General expansions*, §6, pp. 81–84,
the endoscopic parameter ranges over a coset. The weight vanishes off a
finite elliptic subset. In §9, pp. 115–117, (9.2) splits a weighted
summand before (9.4) groups the terms into orbits. The finite support
of the weighted summand alone need not be invariant under each of the
translations used after splitting.

`OrbitClosureStatement` is an elementary way to justify this interchange.
Let `pos` embed the parameter set into an abelian group. Index the split
terms by a finite type `I`, and for each `i` give a finite group `Q i`
and a homomorphism `shift i` into the abelian group. Every finite set
`S` of parameters has a finite superset `U` containing all translates of
its members which occur in the parameter set. Here closure is required
for each of the groups separately. Existence of each translate as a
parameter is a separate property, as in `LiftOrbitsStatement`.

The same `U` works for any function $f$ supported on `S` satisfying
$f(x)=\sum_i e_i X_i(x)$ on the full parameter set. Then
$$
\sum_{x\in S} f(x)=\sum_i e_i\sum_{x\in U} X_i(x).
$$
No finiteness of the support of an individual $X_i$ is required. The
enlargement comes from acting by all elements of the finite product of
the translation groups.
