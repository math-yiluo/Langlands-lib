# Extending pure Hecke trace weights

With decomposable adelic tests, the good factors initially range over a
multiplicative monoid of pure arrays at each place. A spectral summand gives a
multiplicative scalar on that monoid. `pureHeckeCharacter` extends it to a
complex algebra character of the monoid algebra. Evaluation on the basis
recovers the original character. The finite coefficient sum preserves
uniform bounds and extends simultaneous conjugation of the basis values.

`pureHeckeTraceWeights` extends an equality of the two summable spectral
expansions for all pure arrays to all choices in the monoid algebras. At the
finitely many varied places, expand the product as a sum over the product of
the coefficient supports. Take the same finite linear combination of the
original trace equalities. Both sides retain their `HasSum` identities and
the given comparison constant. Thus decomposable tests suffice for the
algebra-valued Hecke variation used by bounded-character separation.

`productSphericalCharacter` is the character of a pure tensor over a finite
family of complex algebras: given an algebra character of each factor, it
sends an array to the product of the values of the characters at its
coordinates. It is multiplicative on arrays.
`productSphericalCharacter_injective` shows that it determines the family of
characters: the array with one coordinate \(h\) and the unit elsewhere has
product character equal to the value of the corresponding coordinate
character at \(h\).
