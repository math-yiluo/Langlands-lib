# Fixed defining cocharacters for twisted standard parabolics

Let $T$ be a maximal split torus of a connected reductive group, and let
$\theta$ preserve $T$ and its chosen simple system. For a union $J$ of
orbits in the simple system, `fixedStandardCocharacter` chooses a
$\theta$-fixed integral cocharacter of $T$ with pairing zero on $J$ and
strictly positive on its complement in the simple system.
`exists_fixed_dynamic_of_index` realizes the corresponding standard
parabolic, Levi and radical by one cocharacter $\chi$ of the group satisfying
$\theta\circ\chi=\chi$. In particular the values of $\chi$ themselves are
fixed. This matters when placing those values in a twisted centralizer.

The assertion in [StableCocharacter](../TwistedParabolic/StableCocharacter.md)
that an exactly invariant integral standard cocharacter can fail to exist
needs qualification. Summing an arbitrary standard cocharacter over the
order of the simple-root permutation guarantees only a central defect.
For the same standard parabolic, `exists_periodic_lift` allows a choice
whose sum over a full period is exactly invariant.

The proof combines the rational relative root system of
`RelativeRootReflectionData.rootPairing_isRootSystem`, the transport formula
`FixedSubtorusReflection.coroot_transport` and the orbit sums in
`TwistedParabolic.StableCocharacter`.

* On the dual of the rational root span, the coroot functionals span the
  whole space. For any lattice endomorphism fixing the coroots, `lift_pairings`
  lifts a positive integral multiple of a functional to a cocharacter fixed
  by that endomorphism. Induction on the span uses the product of denominators
  for addition and the numerator and positive denominator of a rational
  scalar for scalar multiplication.
* The automorphism of the torus permutes the coroots by transport and
  uniqueness. The order of the permutation on the finite set of relative
  roots therefore gives a power fixing every coroot. Applying the lifting
  argument to the functional of any cocharacter gives `exists_periodic_lift`,
  preserving all root pairings up to a common positive integer. No periodicity
  of the automorphism on the central directions is required.
* Start with a standard cocharacter from `standardCocharacter`. The lift has
  the same zero and sign conditions. Sum its iterates over a full period.
  Stability of $J$ preserves the standard conditions under this sum, and
  periodicity makes the sum exactly fixed. Applying the dynamic description
  of the three standard subgroups gives the last assertion.
