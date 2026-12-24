# Proof for an active Levi tuple

The theorem `tupleVanishing` proves `TupleVanishingStatement` of the module
`Langlands.Stabilization.Vanishing.TupleVanishing`, the vanishing of the
contribution of one active Levi tuple on a finite union of orbits, for (9.4)
of Arthur, *A stable trace formula I. General expansions*, §9. It combines
`orbitCancellation` (module `OrbitCancellationProof`) with `liftOrbits`
(module `LiftOrbitsProof`).

`LeviDirections.splits` transports bijectivity of the real diagonal
map to either model of the fixed centres, by substitution of the
specified preimages. The ordinary model supplies the hypothesis of
`liftOrbits`. Its inclusion of (9.3) into the ordinary intersection
quotient, followed by `inAmbient` and the coordinate isomorphism,
gives `shift`. On a representative the inclusion is the projection
from the simply connected torus. Substituting this formula into the
translation law from `liftOrbits` gives multiplication of positions
by `shift`.

For each orbit, invariance of `project` puts all the inverse images
under `mark` in the fibre of a single label. `Transfers.term_eq` allows
us to use that label throughout. `Transfers.sum_zero` applies
`orbitCancellation` with the simply connected real model and the
comparison law on that fibre. The identity element acts trivially,
so the orbit has the required reference position.

`PlacedTuple.reduce` carries out the summation for any family of
terms with this fibrewise cancellation property. Map the finite set
by `mark`. Closure under the translations
of positions implies stability of the mapped set under the action.
`sum_zero_of_orbits` extends the summand by zero outside this set and
applies the multiplicity-one sum formula from `liftOrbits`. Every
chosen representative belongs to the set, so the extension has no
effect anywhere on its orbit. The preceding fibre computation now
annuls each inner sum.
