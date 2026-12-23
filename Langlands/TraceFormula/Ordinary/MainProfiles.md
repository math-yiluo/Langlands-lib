# Compact profiles on the ordinary main term

`infinitesimalParts` is the full adelic selection of isotypic parts for an infinitesimal character $\nu$. Both auxiliary subgroups are trivial and the eigenvalue function is constant one, as in `UnitaryClass.HasInfinitesimal`.

Suppose the compact at infinity in the test data is the inverse image of a maximal adelic compact under the inclusion of the infinite factor. Then `mainTerm.finiteProfiles_infinitesimal` gives finite dimension at each Hecke bound on the main term with infinitesimal character $\nu$. The term acts on the canonical automorphic quotient and includes the selected residual spectrum. At radius $t$, `mainTerm.finiteProfiles_radius` requires in addition that the set `profileCharacters` be finite at each bound.

## Proof

For any trace term whose inflation gives the specified full action, `TraceTerm.infinitesimal_le` maps the selected parts into the adelic selection. An irreducible representative satisfies the selection by `UnitaryClass.ofModel_hasInfinitesimal`, and `TraceTerm.inflatedPart_val` identifies the underlying isotypic spaces. Take closed sums. `TraceTerm.profileSpace_le_adelic` intersects this inclusion with the finite-level profile condition, which uses precisely the inflated action.

On the main term, `mainTerm.action_projection` identifies the full action with the canonical right action. Apply `canonicalSelectedProfile_finite` from `CanonicalProfileFiniteness` with the two trivial subgroups, then pass to the subspace just obtained. The radius assertion follows by `TraceTerm.finiteProfiles_radius`.
