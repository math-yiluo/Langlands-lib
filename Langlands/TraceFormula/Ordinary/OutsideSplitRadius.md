# Uniform support on the split torus at a fixed radius

In the split diagonal Levi of $\mathrm{SL}_2$, let $D$ be a discrete component,
$t$ a radius and $f$ a test in the ordinary ambient Hecke space for the
compacts of $D$. For $π$ in `D.support t`, `orbitCharacter` is the Hecke
character from `discreteCharacter`. Define `visibleOrbits` to consist of
those $π$ whose scalar transform against $f$ is nonzero at **some** real
twist. This is a support criterion for integrating the outside factors of
Arthur, *A stable trace formula I*, §3. The test here is on the Levi.

`visibleOrbits_subset` puts all these classes into `profileClasses` for the
main term using any single Hecke bound on $f$. Indeed a supported class
occurs in the main term by commutativity. A twist agrees with the original
character on the norm-one subgroup because the logarithmic height vanishes
there. Left translation of the scalar transform forces triviality on the
finite level. At infinity `scalar_profile` places the twisted character
in the required finite-dimensional coefficient space. Its integrability
hypothesis on the product follows even from nonvanishing, since Lean assigns
zero to an undefined Bochner integral. Now `mem_profileClasses` applies.

Consequently `finite_visibleOrbits` gives a finite set **uniform in the twist**
under `TraceTerm.FiniteProfiles` for the main term at $t$. This hypothesis
concerns the dimension of selected compact profile spaces and is independent
of the outside coefficients.

`orbitPairing` multiplies the transform by `D.data.aDisc` and an arbitrary
orbit scalar on the quotient in orthogonal coordinates. Outside the visible
set it is identically zero. For any measure on the quotient, if the weighted
pairing on each orbit is integrable, `sum_integral_orbitPairing` proves
summability of the integrals of its norm, integrability of the sum and
interchange with the integral. All sums reduce to the same finite set.
This argument concerns a fixed radius and does not sum over radii.
