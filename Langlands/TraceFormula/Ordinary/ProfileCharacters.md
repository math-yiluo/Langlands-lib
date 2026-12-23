# Infinitesimal characters detected by one compact profile

Let $T$ be a trace term. Fix the compact test data and one Hecke bound $b$, and let $X$ be the corresponding fixed-level profile subspace in the inflated action. For a Cartan frame $C$ and radius $t$, `TraceTerm.profileCharacters` consists of the infinitesimal characters of radius $t$ which occur on an isotypic part $V$ of $T$ with $V\cap X\ne 0$.

`profileSpace_finite_of_characters` proves finite dimension of the radius profile space if this set is finite and the profile space for each of its characters is finite dimensional. `finiteProfiles_radius` applies this criterion to all bounds, allowing the finite set to depend on the bound.

To see why the criterion handles the closed sum, form the finite-dimensional sum $W$ of the single-character profile spaces. Each selected part intersects $X$ inside $W$, since a nonzero intersection detects the corresponding character. Each part is closed and invariant under the inflated action. Its orthogonal projection preserves $X$ by `starProjection_mem_profileAtLevel`. Therefore `inf_closure_sSup_of_finite` from `SelectedProfileSpan` places the entire intersection of the closed sum with $X$ inside $W$.
