# Finite profiles from compact discrete tests

`DiscreteComponent.CompactDiscreteTests` requires compact operators for
smooth compact tests on the canonical discrete spectra of the group and of
each Levi indexed by a proper term with a regular Weyl class. The condition
concerns the canonical actions on the respective quotients. It makes no
reference to a central lift, a test level or an infinitesimal radius.
`canonicalCompactTests_of_traceClass` supplies each such condition from
trace class via the Hilbert–Schmidt ideal.

Assume also that the real span of the radius frame contains a cocharacter
basis as in `HasCocharacterBasis` and that the infinite test compact is
maximal. Under these hypotheses `finiteProfiles_of_compactDiscreteTests`
gives finite-dimensional profiles at every radius. Applying this in every
component, `DiscreteSystem.estimated_of_compactDiscreteTests` proves the
translate estimates used by the ordinary discrete distribution for every
level and central test. The compactness conditions themselves are hypotheses.

The argument combines four facts.

1. The inclusion of the discrete spectrum takes the compressed canonical
   operator to the ambient integrated action on that domain by
   `coe_canonicalDiscreteIntegratedAction`. Thus smooth tests on the discrete
   subspace are compact as maps into the ambient space.
2. `CompactTestsOn.average` extends compactness on that closed invariant
   subspace to real continuous compactly supported averages. Restricting the
   domain to the intersection with the orthogonal complement of cusp forms
   gives the residual estimate.
3. For the proper terms `compact_inducedTestOperator` transfers the Levi
   hypothesis to the inducing space at zero. Applying the smooth approximation
   there gives compactness of the required inducing averages.
4. `HasCocharacterBasis.exists_adapted` supplies an adapted frame and its
   radius Casimir. `finiteProfiles_of_compactAverages` then applies, and
   `estimated_of_finiteProfiles` passes to the central tests componentwise.
