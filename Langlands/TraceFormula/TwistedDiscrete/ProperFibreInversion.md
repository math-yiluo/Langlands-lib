# Fourier inversion for selected main and proper spaces

`SelectedFibreEstimate` requires `UniformFibreEstimate` for the closed spans selected by infinitesimal and outside-place labels. It ranges over all compact adelic tests and all matching disintegrations. In particular the frequency and fibre traces satisfy inversion at every fixed height. The bounds are uniform for right factors in the operator unit ball.

## Selection from counted spectra

Assume `DistinctLabels`, compactness of the outside group and eventual membership of each adelic point in the local levels. For an isometric action with almost everywhere strongly measurable orbits and trivial action on the lifted fixed heights, `CountedDiscreteSpectrum.selectedFibreEstimate` chooses a compact open finite level of left invariance for the given test. The counted spectrum gives elliptic rows on the selected spans at this level. `EllipticRows.uniformFibreEstimate` then proves all the estimates and inversion. The outside group need not coincide with the test level.

## The two applications

Suppose the automorphism preserves the positive split centre. This ensures that the lifted fixed heights are fixed by the automorphism, hence killed by the normalizing character. The character is continuous and trivial on the norm-one subgroup, so `characterSpectrum` transfers the counted spectrum to the twist.

* `CanonicalDiscreteTraceClass.selectedFibreEstimate` starts with the ordinary discrete estimate on the canonical quotient. The equivalence with counting and the transfer give the result for `Datum.action`.
* `ProperLeviTraceClass.selectedFibreEstimate` starts with the ordinary discrete estimates on proper inducing groups. For a given inducing parabolic with proper principal image and a right action at parameter zero, the induced trace theorem gives the count before twisting. Continuity gives measurable orbits for the twist, and the induced centre theorem gives triviality on lifted fixed heights. Apply the transfer and the selected estimate to this individual space.
* `selectedFibreEstimate_of_lowRank` discharges the proper Levi estimates when a standard family for the ambient group has at most one simple relative root. The right action and the centre and label conditions remain hypotheses.

These applications are derived from the ordinary trace and counting equivalence, the induced trace theorem, invariance of counting under unitary height characters, and normalized fibre inversion.
