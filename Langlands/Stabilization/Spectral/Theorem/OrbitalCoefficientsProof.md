# Isolating the remaining semisimple classes

`orbitalCoefficients` proves `OrbitalCoefficientsStatement` from the two
class expansions, reduction outside the specified locus, and, for recovery,
independence on isolating tests. These are the orbital calculations of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.8.1, p. 1241, and X.8.5, p. 1247.

Evaluate both finite expansions on the same test and distribute the
subtraction. The class term is zero off the remaining locus by reduction,
and on that locus whenever all its orbital values vanish. On a pure test
with one factor in the joint kernel this applies to every class, proving
vanishing of the regrouped difference.

Conversely, fix one remaining class and restrict to the unit tests isolating
it. `finsum_eq_single` identifies its term with the full difference. When
that difference vanishes, the coordinate differences give a zero linear
combination of the orbital forms on those tests. Independence makes every
coordinate difference zero. Substitution in the original expansions gives
equality as distributions on the entire invariant quotient. Together with
reduction this proves equality for every stable semisimple class.
