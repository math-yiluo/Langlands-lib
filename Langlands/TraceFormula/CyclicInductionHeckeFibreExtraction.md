# Restricting trace expansions to the Hecke fibre in cyclic induction

Henniart and Herb, *Automorphic Induction for GL(n) (over Local
Nonarchimedean Fields)* (1995), §8.10, printed p. 177, separate the
unramified Hecke characters in the equality of spectral expansions. This
module applies that step to supplied factored expansions on a common
spherical tail, with a reference term on the upper side. At each tested
place the upper Satake labels have the induced Euler polynomials of the
given upper spectra. The lower Satake labels have the Euler polynomials
of the lower spectra. The comparison hypothesis supplies convergent
expansions that agree up to a single scalar after every finite spherical
insertion. At each tested place and each Hecke element the two families
of character values have a common bound, and a single Hecke element
realizes their complex conjugates.

The proof uses the standard Hecke elements to identify equality of Satake
characters with equality of their Euler polynomials. On the upper side
this gives the pointwise fibre criterion at every tested place and the
cofinite Euler identity. On the lower side the chosen rank equality and
cofinite unramifiedness turn the same criterion into arithmetic weak
induction of the reference spectrum.

For each distinguished test, `boundedCharacterTraceComparison` compares
the coefficient sums on the two fibres. The empty set of spherical
insertions gives summability before restriction. Restricting the
summable families and absorbing the comparison scalar into the lower
coefficients gives two convergent sums with a common value. The index
types and rescaled coefficients work for all distinguished tests,
including when the lower fibre is empty.
