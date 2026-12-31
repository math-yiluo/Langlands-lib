# Stable refinement of a single geometric twisted orbit

The theorem `specialOrbitRefinement` applies `specialOrbitReduction` to
the geometric and arithmetic inertia theorems in the same universe.
The conclusion gives a finite set of representatives for the special
points of a fixed geometric orbit that admit the prescribed local
witnesses in a compact set.

In the reduction, a difference of special cochains defines a function
on the absolute Galois group with values in a finite set of cosets of
the stable subgroup. The fibre of its value at the identity is an open
subgroup of bounded index. The theorem `twistedOrbitInertia` supplies
the valuation tests that force membership in this subgroup. Compactness
gives uniform bounds for the tests as the witnesses vary.
The theorem `compactInertiaFiniteness` then leaves only finitely many
possible subgroups. For each of them the functions factor through a
finite coset space, and equal functions yield stably conjugate points.
The construction and the case of an empty family of witnesses are
explained in `SpecialOrbitReductionProof`.
