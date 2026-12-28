# Finite support across all radii for rational split torus tests

Fix a discrete component $D$ for the split diagonal torus of $\mathrm{SL}_2$
over $\mathbb Q$ and $f$ in the ordinary Hecke space of its test compacts.
`rationalVisible D f` consists of the pairs $(t,\pi)$ with $\pi$ supported
at radius $t$ for which some real twist of the associated Hecke character
has nonzero test transform. `finite_rationalVisible` proves finiteness of
this entire set, uniformly over all real twists. The test compacts may
be different from the maximal compact in the induction data.

This is a consequence of `OutsideSplitRational` and the selected profile
finiteness theorem for the canonical right action.

* `finite_infinite_compact` restricts the canonical norm-one projection to
  a compact subgroup at infinity. Compact subgroups lie in the norm-one
  group after inclusion in the adeles, so projection fixes their elements.
  By `rational_projection` the identity is open in this subgroup. It is
  discrete and compact, hence finite.
* `rational_profiles` uses `infinitesimal_of_projection` to bound the set of
  profile characters by a singleton. For each infinitesimal character, pass
  to the full adelic selection by `TraceTerm.profileSpace_le_adelic`. Keep
  the finite level and allow every complex function on the infinite factor
  of the maximal compact in the induction data. The space of these functions
  is finite dimensional by the first step. Now `canonicalSelectedProfile_finite`
  bounds the larger space, and `TraceTerm.finiteProfiles_radius` applies.
* `finite_visibleOrbits` gives finitely many detected classes at the radius
  of the augmentation. By `radius_eq_rationalRadius`, their image in the
  dependent sum over all radii covers `rationalVisible D f`.
