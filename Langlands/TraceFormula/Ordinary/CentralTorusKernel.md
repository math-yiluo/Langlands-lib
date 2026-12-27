# Height and principal quotients of central tori

Let \(j:T\to G\) be a central closed immersion of a torus into an affine
algebraic group. `CentralTorus.dual_injective` proves that the induced map
of real character duals is injective. For a split component \(i:S\to T\),
the composite \(S\to G\) is a central split subtorus. By
`CharacterRestrictionFiniteIndex.finiteIndex_range_characterRestrict`,
restriction of ambient characters to \(S\) has finite-index image.
Two real additive functionals agreeing on that image agree on each
character after multiplication by the index, hence agree everywhere.
The map from the real character dual of \(S\) to that of \(T\) is an
isomorphism by `realCharacterDualRestrictionEquiv`. Factoring the injective
map through this isomorphism gives the assertion.

Over a number field, `normOne_iff` now follows from functoriality of
the character logarithm. Thus `toKernel` maps \(T(\mathbb A)^1\) onto
the kernel of the ambient height in \(j(T(\mathbb A))\).
`principal_iff` identifies the preimage of the principal subgroup using
`ParabolicIwasawaMeasure.mem_rationalSubgroup_of_map`, the rational point
criterion for a closed immersion, and `mapNormOne_rationalNormOne`.

For a `CentralDatum` whose central group is this adelic image,
`compact_principal` proves compactness of the quotient used in the
central average. The norm-one torus has compact representatives modulo
rational points by `hasCompactNormOneRationalCover_of_isTorus`. The map
on the two quotients is continuous and surjective, so its target is
compact. The argument applies in particular to induced tori.
