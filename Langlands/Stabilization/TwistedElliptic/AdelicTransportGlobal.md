# From slice comparisons to adelic transport

`AdelicPair.transportsFrom_of_slices` reduces the existence clause in
[AdelicTransportSteps](AdelicTransportSteps.md) to a local construction.
Given an adelic pair \(P\), assume Haar measures on all the one-place
subgroups of its stabilizers with `SliceComparison` at every place for
every ordered pair of representatives and every closed matrix
representation of \(P.H\). The conclusion is `P.TransportsFrom da m`
for some family \(m\), given any Haar measure \(da\) on the adelic
points of \(P.A\).

At the identity the stabilizer is the adelic image of the original
subgroup. Indeed, the Galois action fixes each extended adelic point,
so [descent for the closed immersion](InnerOutsideDescent.md) and
injectivity of extension give `stab_one`. Use the resulting
topological group isomorphism to impose the prescribed measure there,
and start with arbitrary Haar measures at the other representatives.
The stabilizers are closed and defined place by place. Thus the
[box formula](TraceDensityInsertion.md) supplies outside measures for
the chosen global and one-place measures.
[TraceDensityNormalization](TraceDensityNormalization.md) rescales the
global and outside measures while keeping the identity measure fixed.

Choose one closed matrix representation. For related representatives,
the inverse of `stabConj` acts by \(z\mapsto g^{-1}zg\). Applied to this
conjugation,
[TraceDensitySliceComparison](TraceDensitySliceComparison.md) gives
preservation of the slice measures. Use the empty exceptional set to
obtain global equivariance by
[TraceDensityWhole](TraceDensityWhole.md). In particular, conjugation
by a stabilizer element preserves its Haar measure. Composing with a
left translation by \(g\) gives right translation by \(g\), proving
right invariance.

When the away groups agree at a place, use the identity equivalence
outside that singleton. The same normalization gives equality of the
real outside masses. For each requested representation,
`SliceComparison.compare` with the representatives in reverse order
then gives the required target-over-source tube comparison.
