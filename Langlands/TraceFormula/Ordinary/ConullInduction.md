# Restricting induction to conull sets of twists

Arthur, *A stable trace formula. I. General expansions*, §3, pp. 45–46,
uses the measure (3.11) and describes a version of the spectral
parametrization in terms of inducing orbits in general position. The
construction here separates two effects of deleting exceptional twists.

`InducingFamilies.Conull` assigns to every discrete inducing class on
every axis a measurable subset of full measure. `Conull.families` keeps
the original branch maps for integration and replaces the multiset by
the empty multiset at excluded twists. This is a convention for indexing
the transpose on the retained families. It makes no assertion that
induction at an excluded point is the zero representation.

The diagonal axis is a singleton of mass one, so every diagonal twist
survives. The new multisets coincide with the old ones almost everywhere
on each inducing axis. The measure `spectralMeasure` is unchanged since
it uses only the branch maps, discrete classes and measures on the axes.
The retained spectrum lies in the original spectrum. `Conull.lists` keeps
the same measurable lists of possible twists and multiplies the original
count functions by indicators of the chosen domains.

The discrete labels and the data defining the outside ratios are reused.
`Conull.occurrences` identifies the new row of the transpose with the
subtype of retained occurrences in the original row, preserving the
index of each copy. `Conull.coefficient` therefore computes the new
coefficient by restricting the sum in (3.12) to that subtype.
`Conull.coefficient_eq` gives agreement at every class whose entire
row survives. Conullness on the individual axes alone gives no such
pointwise conclusion at overlaps. A set of measure zero on one axis
can map to a class of positive mass on a different axis.
