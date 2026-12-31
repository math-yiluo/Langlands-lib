# A single region for the regular weight in twisted rank one

Suppose the based action has exactly one orbit on the relative simple
roots. `rankOneCuts` keeps the one inequality of `leviCuts` for each
rational twisted Levi class of minimal type inside the regular class.
Its core imposes all the corresponding weak upper bounds, including
the walls themselves.

`parameterDensity_one_eq_facetWeight` computes the alternating sum at
trivial character for every truncation parameter. The two parabolic types
are the full set and the empty set. The former contributes one because
the full rational flag space is a singleton, the unique flag is incident,
and `flagLeviClassEquiv` carries it to the unique class of full type.
The latter contributes minus the cardinality of the set of violated
bounds, since each class has just one strict cutoff.

Fix a compact set of norm-one adelic arguments. For a common depth
threshold, `eventually_rankOneCore` identifies this density pointwise
with the indicator of a compact convex neighborhood of zero in the
centralizer parameter space. The upper bound for the heights of rational
translates gives every bound a positive margin at zero. There are only
finitely many bounds. The density has compact support by
`parameterDensity_compact_bound`, so `AffineCuts.facetWeight_eq_indicator`
excludes simultaneous violations by dilation along rays.

`eventually_heightWeight_eq_rankOneVolume` integrates the indicator
against the measure transported from the centralizer quotient. Haar
positivity on the interior and finiteness on compact sets give strict
positivity of its real volume. The depth may depend on the compact set
of arguments and is uniform in the regular class, model and section.

This is an internal rank-one consequence of the regular class truncation
formula, motivated by the volume description of the geometric weight in
Labesse and Waldspurger, arXiv:1204.2888. The region here is specified
by rational Levi inequalities. No identification with a Weyl orbit of
vertices is assumed.
