# Satake labels from the spherical traces of cuspidal factors

`FactoredCuspidalLocalSatakeLabelStatement` starts with an admissible
representation of the finite scheme group and an equivalent irreducible
admissible arithmetic component. It identifies any algebra character computing
the ordinary spherical traces for integral-volume-one Haar as the Satake
character of that component. `localFactor_distribution_eq` transports the
traces to matrix coordinates. The trace of the unit is one, so the integral
fixed space is nonzero by the trace formula for the characteristic function
of a compact open subgroup. Spectrum existence and
`cuspidalLocalSphericalTrace` then identify the Satake label.

`FactoredCuspidalSatakeLabelsStatement` compares numerical spectra on the
complement of a fixed level with the spectra of a presentation. At a place
where both are defined, the two satisfy the same spherical spectrum equations
for the same irreducible admissible component. Uniqueness gives equality of
the Euler polynomials. This allows all spherical places outside the level to
carry labels, including places in the presentation's finite exceptional set.
