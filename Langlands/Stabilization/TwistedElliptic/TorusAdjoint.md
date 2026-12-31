# Adjunction for tori in dual-centre coordinates

Fix a homomorphism $p:T\to U$ of tori over a number field. The theorem
`HasseCharacters.torus_adjoint` gives pointed character bijections for
$T$ and $U$ satisfying
$$
  e_U(p_*x)(b)=e_T(x)(p^*b),
$$
where $p^*$ is `Singular.dualCentreShaMap` on the localization kernels.
The two bijections are chosen for the specified morphism.

This is a change of coordinates in `Elliptic.torusShaDuality`, the torus
duality of Kottwitz (1984), (3.4.5.1). The cocharacter lattice of each
torus is identified with its algebraic fundamental group using
`Endoscopy.LocalDuality.torusFundamental`. This gives `torusLatticeEquiv`.
Its compatibility with $p$ follows by taking the full torus as the chosen
maximal torus of the target. The inverse is Galois equivariant by the
intertwining identity for `torusToFundamental`.

Use the fundamental group coordinates on $U$ in `torusShaDuality`. On
$T$, `Singular.centreTransport` identifies the localization kernel in
fundamental group coordinates with the kernel in cocharacter coordinates.
Compose the pullback of dual centres for $p$ with the latter coordinate
change. On points this composite is restriction along the cocharacter
map, by `torusLatticeEquiv_natural`. On degree-one cohomology the equality
of composites follows from `ProfiniteCohomology.coeffMap_comp`. Precomposing
the source characters with the change of coordinates thus gives the
required adjunction, preserving the trivial character.
