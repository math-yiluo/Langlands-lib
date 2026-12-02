# Spherical spectra of the upper components at a specified place

`CyclicScalarUpperSphericalAtPlaceStatement` assumes an upper cuspidal
presentation whose form classes lie in a fixed Weil summand. At any finite
base place with a twisted spherical character of the summand, each actual
irreducible admissible component above that place admits a spherical spectrum
whose Satake character is the corresponding component of the twisted
spherical character. The statement applies to the actual local components
at that place, including places in the exceptional set of the presentation.

`cyclicScalarUpperTwistedCharacterOrdinary` turns the twisted ratio into the
product formula for ordinary traces. Via `cyclicScalarUpperExternalEquiv`, the
ordinary trace at the unit is then the product of the unit traces of the
presented local components and is one. Each unit trace is the dimension of
the space fixed by the integral subgroup. Each factor therefore has nonzero
fixed vectors and admits a spherical spectrum by
`LocalRealization.exists_sphericalHeckeSpectrum`. The spherical characters of
these spectra are computed in the tower completions by
`localTowerSphericalCharacter`. They agree with the given characters by
`eq_of_external_hasSphericalScalar`.

This is the spherical Hecke comparison at the specified place in the argument
of Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter I, §§4 and 6.3. The trace and actual presentation
identifications are derived from the indicated Library results.
