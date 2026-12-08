# Completing a family of finite-place tests at a regular rational point

Fix a cyclic degree-\(d\) extension \(L/K\) of number fields, positive
rank \(m\), a restriction basis, a unitary Hecke character with
idele-class norm kernel, and a nonzero sign eigenvector for the
cyclic generator. Fix a finite level and an upper rational point
with regular semisimple restriction. Some tests at the level are prescribed.
Their upper orbital integrals at that point are nonzero for every
compatible centralizer and quotient measure. At each prescribed
place other than the distinguished place, the pair matches.
With the specified local Haar measures, giving the upper integral
group mass one at the level, `cyclicInductionFiniteTestCompletion`
keeps those prescribed functions and fills in the remaining
finite factors. The upper orbital integrals are nonzero at the
level and matching holds there away from the distinguished place.

Nonvanishing in the unique upper completion can be transported
to the tensor group using `uniquePlaceTensorGeneralLinearEquiv`.
This isomorphism sends the rational localization to the entrywise
completion and transports compatible measures and orbital
integrals. At each unprescribed place of the level, the result
uses `cyclicInductionRationalFiniteOrbitalTest`.

Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), §8.6, p. 175, completes the finite
test array for central-character tests at a strongly regular projective
element. The statement here uses compactly supported tests and regular
semisimple restriction in the matrix groups. It uses the product formula
of §7.4, the measured matching of §7.5, and the product-algebra descent
used for spherical tests in §7.8.
