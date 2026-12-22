# Spherical labels of the ordinary discrete family

The character formula of Arthur, *A stable trace formula I*, §3,
pp. 39–40, (3.5)–(3.6), can be organized using the spectral parameters of
`TwistedDiscrete.NormalizedDiscrete`. The indices here are constructed
before central projection. `DiscreteData.labels` takes the pairs of an
infinitesimal character and a character of the outside level Hecke algebra
that select an isotypic part of the main action or of an actual inducing
action. It permits cancellation among terms. `heckeLabel` uses volume one
for the level and extends the double coset values by zero off the away
group. `LabelFibre` takes the specified radius for the same archimedean
frame as `DiscreteData.atRadius`.

For a common class the infinitesimal parameters coincide by
`UnitaryModel.Selected.unique`. On a nonzero fixed vector the double coset
sums agree, so their scalars agree. Finite transversals exist by
`outside_transversal`, using compactness of the image of the away level
and eventual membership for adelic points. The zero extensions then agree
everywhere. This proves disjointness for `DiscreteData.slices`.

`mem_slices` uses occurrence of a class with nonzero coefficient and
uniqueness of its radius to place any of its Hecke labels in the index
set. `trace_labels` and `projected_labels` apply the respective regrouping
theorems of `SpectralSlices`. They require translate estimates and the
existence of a Hecke label for each nonzero contribution. In the projected
case this last condition only concerns classes with the prescribed central
character. `labelTrace` uses the same probability measure on the principal
central quotient as the full projected trace.
