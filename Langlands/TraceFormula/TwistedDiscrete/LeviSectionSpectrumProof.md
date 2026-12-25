# Proof of discrete support for Levi sections

`leviSection_mem_discreteSpectrum` proves the assertion at a fixed form and compact
argument. `leviSectionSpectrum` quantifies these data.

1. `discrete_of_automorphic` adapts the finite-projection argument in
   `AdelicFiniteProjectionReduction` to an arbitrary square-integrable class
   represented by a split-invariant automorphic function. Fix its finite level,
   a finite-codimensional central ideal and the span of its archimedean compact
   slices. Rational Harish-Chandra finiteness gives a finite-dimensional space
   for these constraints. By `squareIntegrableProjectionAutomorphy` the projection
   to each closed invariant subspace has a representative with those same
   constraints. Thus all projections of the class lie in one finite-dimensional
   space of classes. `mem_discretePart_of_starProjection_mem` gives discreteness.
2. For the translated Levi restriction, the compact obtained by inverse image
   need not be known to be maximal. `exists_compact_finite` adapts the compact
   calculation of `AdelicIwasawaLeviSliceAutomorphy`. Choose a maximal infinite
   Levi compact conjugate by a radical element into the ambient infinite compact.
   Complete it with the finite factor of a maximal adelic compact of the Levi.
   For a translate by the infinite Levi compact, conjugate the resulting ambient
   compact element by the infinite part of $k$. The finite part commutes with it,
   and normality of the radical in the parabolic puts the discrepancy in the
   radical acting on the left. Its invariance reduces the translates to the
   linear image of a finite-dimensional space of ambient translates.
3. Apply `isAutomorphicFunctionOn_translatedLeviRestriction` and use this new
   compact finiteness. The inverse half modulus is a height twist on the identity
   parabolic of the Levi, with parameter pulled back from the parabolic along the
   Levi embedding. The height identity and `parameterPower_pullback` identify
   the twist with `normalizedLeviValue`. The full-group twist lemma
   `IsIwasawaCompact.isAutomorphicFunctionOn_parameterTwist_of_isIso` preserves
   automorphy. `normalizedLeviValue_invariant` supplies split invariance, and
   `leviSection_ae` identifies the class. The first step now applies.
