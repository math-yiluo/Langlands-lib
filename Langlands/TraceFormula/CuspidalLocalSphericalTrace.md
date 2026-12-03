# Spherical trace ratios of an actual lower local component

For an irreducible admissible local realization with an actual spherical
spectrum, `CuspidalLocalSphericalTraceStatement` identifies any character
of the normalized spherical Hecke algebra giving the ordinary trace ratios
as the Satake character of that spectrum. This is a local statement about
the given realization and spectrum.

The lower unit test is the characteristic function of the integral
subgroup. Its trace is the dimension of the fixed vectors, which is positive
by the nonzero fixed space in `HasSphericalHeckeSpectrum`. The theorem
`localSphericalCharacter` gives the Satake character of the actual spectrum
and the scalar identity on integrated operators. Apply this identity to
ordinary traces and cancel the nonzero unit trace against the proposed
trace ratios.

This is the lower spherical character calculation for the comparison of
ordinary and twisted terms in Arthur–Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula* (1989), Chapter I, §§4 and 6.3.
