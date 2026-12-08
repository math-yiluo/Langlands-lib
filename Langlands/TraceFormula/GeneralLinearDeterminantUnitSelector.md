# A discrete-series selector on the determinant-unit slice

The distinguished-place test in Henniart–Herb §§8.3–8.7 detects a discrete
series through a pseudo-coefficient. Given an irreducible admissible
square-integrable representation at a finite completion and a Haar measure,
`generalLinearDeterminantUnitSelector` gives a Schwartz–Bruhat test supported
on \(|\det|=1\) with nonzero trace on the reference. In the reference and
comparison carrier universes, an admissible generic unitarizable
representation whose trace there is nonzero is equivalent to a unitary
unramified determinant twist of the reference.

The Paley–Wiener construction supplies a pseudo-coefficient annihilating the
proper induced characters. The compact lift normalizes it on determinant
slices. Its cutoff to determinant degree zero is the sum of the twists of
the test by powers of a primitive root of unity, divided by the rank.
The powers give square-integrable twists with the same central character
because the determinant degrees of central elements are multiples of
the rank. Their traces on the pseudo-coefficient are zero or one, and
the trivial twist contributes one. Thus the cutoff has nonzero trace on
the reference representation.

The degree cutoff preserves proper induced character vanishing, which
implies vanishing orbital integrals at regular nonelliptic classes by
parabolic descent. `determinantSliceSpectralSelection` gives the selection
property at both carrier universes. The new selector can be used as input
to `cyclicInductionGaloisSelectionTest`.

Reference. Guy Henniart and Rebecca Herb, *Automorphic induction for GL(n)
(over local non-archimedean fields)*, Duke Mathematical Journal 78 (1995),
131–192.
