# Individual terms attached to minimal parabolics

`HasAtMostOneSimpleRoot G` means that for every maximal split torus and
generic cocharacter the set of simple relative roots has at most one
element. This condition is used to recognize minimal parabolics in the
ordinary proper sum. The estimate for an individual minimal parabolic
works in arbitrary rank.

## Reductions for the Levi subgroup

For a minimal parabolic, `parabolicDynamic` gives a cocharacter
presentation. The split component of its Levi is then maximal split in
the ambient group, hence also in the Levi by `IsMaximalSplitTorus.of_comp`.
It is central there, so `noProperParabolic_of_central` rules out proper
rational parabolics in the Levi.

The ordinary index excludes a Levi with full rational image. A full
subgroup functor would give full rational image by transport along the
identity. A full parabolic would also force a full Levi since both
inclusions would be isomorphisms. Under `HasAtMostOneSimpleRoot`, any
nonempty subset of the simple roots would be the whole set. The full
endpoint in `standardParabolicEndpoints` would then give a full Levi.
The indexing subset must therefore be empty and the other endpoint makes
the parabolic minimal. This proves `hasAnisotropicLevis_of_rank`. If the
ambient group itself has no proper rational parabolics the index is empty,
and `finiteProfiles_of_noProperParabolic` also handles the main term.

## Trace on a single regular class

Assume a cocharacter basis for the infinitesimal frame and maximality of
the infinite compact subgroup. For an individual proper pair,
`proper_finiteProfiles_of_hilbertSchmidt` uses compactness of the smooth
averages on its inducing representation. `CompactTestsOn.average`
extends this to continuous compactly supported averages. Frame kernels
give finite-dimensional bounded rows, and the norm-one projection
identifies the action needed by `finiteProfiles_of_boundedRows`.
For minimal parabolics `inducingTests_of_noProperParabolic` supplies the
Hilbert–Schmidt hypothesis by the Levi reduction above.

`minimalTermAt` multiplies the linear form of `FiniteTerm` by the
regular class weight. `minimalTermAt_spherical` multiplies the convergent
character expansion on unramified classes by that same scalar. This
argument uses no estimate for the main term.
