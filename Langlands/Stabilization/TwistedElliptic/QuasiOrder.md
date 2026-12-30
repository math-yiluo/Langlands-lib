# Hasse kernels and the cocenter for quasi-split groups

For a quasi-split connected reductive group $G$ over a number field $F$,
`shaOrder_of_quasiSplit` proves that the cardinality of `ShaOne G` equals the
order of the localization kernel for the dual centre. The argument identifies
the Hasse kernel of $G$ with that of a torus using the maps on torsor classes.
It uses no cyclicity hypothesis on the Galois action.

## Restriction to an ambient maximal torus

First let $D\hookrightarrow H$ be the derived group of a connected reductive
group over a field. Write $q:H\to C$ for the cocenter. Let $S$ be a maximal
torus of $D$ and $T$ a maximal torus of $H$ containing $S$.
`kernel_cocenter_restriction` identifies the kernel of $T\to C$ with $S$ on
all test schemes. A point of this kernel factors through $D$. It centralizes
$S$ after every change of test scheme, since both lie in $T$ and the inclusion
of $D$ is a monomorphism. The maximal torus centralizer theorem in $D$ gives
the factorization through $S$. The reverse inclusion follows from $q|_D=1$.

If $S$ is induced, `isZExtension_cocenter_restriction` shows that $T\to C$
is a z-extension. Surjectivity follows from the surjectivity of $D\times T\to H$
and of $q$. A surjective map of tori is flat, and local finite presentation
follows from finite type over the field. The kernel is central by commutativity
and the derived group of $T$ is trivial.

## Lifting classes

Suppose $D$ is simply connected and quasi-split. Take $S$ inside a rational
Borel of $D$. It is induced by `isInducedTorus_of_borelMaximalTorus`. Extend
it to an ambient maximal torus by `exists_maximalTorus_extension_of_finiteType`.
This proves `exists_cocenter_torus_zExtension`.

Over a number field `bijective_hasse_zExtension` now lifts every everywhere
locally trivial class of $C$ to one of $T$. Mapping on to $H$ gives a preimage
under the map for $q$ by functoriality. Together with `hasse_injective_cocenter`
this gives `cocenterHasseEquivOfQuasiSplitDerived`.

## Passing through a z-extension

For any z-extension $H\to G$ with $G$ quasi-split, the derived group of $G$
is quasi-split by `TorusTransfer.isQuasiSplit_derived`. The induced map of
derived groups is a central isogeny, so `centralIsogenyQuasiSplitLift` gives
quasi-splitness of the derived group of $H$. That group is simply connected by
the definition of a z-extension. Thus `zCocenterHasseEquivOfQuasiSplit` lifts
through $H\to G$ and projects to $C$ by two bijections. Its underlying map is
`zCocenterEmbedding`. Applying `shaOrder_iff_surjective_zCocenter` yields the
order identity. This argument requires no choice of a pairing for $G$.
