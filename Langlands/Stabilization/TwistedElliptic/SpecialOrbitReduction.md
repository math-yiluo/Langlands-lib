# Two inertia inputs for stable refinement

`SpecialOrbitReductionStatement` is an internal implication used in the
study of `SpecialOrbitRefinementStatement`. Its hypotheses keep the
geometric and arithmetic uses of inertia separate.

* `TwistedOrbitInertiaStatement` controls the component of a transporter
  difference for a quasi-semisimple geometric point. Its tests involve a
  finite set of geometric constants, a neighborhood of the identity in the
  absolute Galois group, and finitely many integral coordinates of the
  conjugate in a valued extension.
* `CompactInertiaFinitenessStatement` gives finiteness for open subgroups
  of bounded index containing the Galois elements covered by the tests for
  a fixed neighborhood, compact set of adeles and finite set of geometric
  constants. It allows nonnormal subgroups.

The conclusion bounds the number of stable classes in a fixed geometric
orbit that have an adelic witness in a given compact set. The hypotheses
are statements for all number fields in the same universe as the conclusion.
