# One-place trace densities for a central torus refinement

The theorem `centralDensityStep` proves `CentralDensityStepStatement` of
`EnlargementIndependenceReduction`. For the two representatives in the larger
enlargement, suppose their stabilizers coincide away from the chosen place.
Then the projected stabilizers also coincide away from that place. If both
pairs of Haar measures satisfy the one-place trace density conditions, the
central integration identity for the first pair of source and target measures
implies the identity for the second, with the same kernel measure.

## Equality away from the selected place

The given projection identities identify the target representatives with
`Refinement.rep` by subtype extensionality. `Refinement.away_eq` in
`AdelicRefinementAway` proves equality away from the selected place. It uses
openness of the adelic projection to lift points near the identity. Regular
functions on the connected local models extend each inclusion from this
neighborhood to the whole local stabilizer. This argument allows the adelic
image of the central projection to be a proper open subgroup.

## The local chart calculation

`Refinement.integrates_of_density` chooses closed matrix representations of
the two ambient groups and specializes the density assumptions to them. For
an infinite place the density exponent is its multiplicity, and for a finite
place it is one. In each case the completion supplies `ChartField`. The
placewise description of each stabilizer and `IsPlacewise.atOnly_of_model`
identify the subgroup supported at this place with the points of its local
model. Insertion at this place gives the corresponding map for the torus.

`Refinement.integrate_models` uses `Refinement.compatibleSlices` in
`AdelicRefinementCharts`. In the source, multiply the same kernel parameters
by local lifts of quotient parameters for each representative. The two
quotient tangent bases are related after scalar extension by conjugation and
a change of basis. On the source the additional kernel block is the identity
by centrality, so the relative trace densities agree. The product parameters
also give the same kernel slice for the two pairs on all sufficiently small
balls.

## Cancellation of the Haar scalar

The stabilizers are closed and placewise, and the source stabilizer is the
full preimage of the projected stabilizer. Thus `CompatibleSlices.integrates`
in `AdelicTubeCancellation` applies. Haar uniqueness first supplies the second
integration identity up to a scalar. With common outside Haar measures, the
two tube comparisons give limits for local ball mass ratios in the adapted
charts. Integrating over the common slice and cross multiplying shows that
the scalar times the source ratio equals the target ratio for all sufficiently
small positive radii. Their common limit is positive by nonsingularity, so
the scalar equals one. This gives the required unscaled identity.
