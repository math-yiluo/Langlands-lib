# Character sums at special points

Labesse (2004), Proposition V.3.1, pp. 526–527, compares the sum of
orbital integrals at a special point with the sum at a rational point
having that special prenorm. Theorem V.3.2 on p. 527 uses the comparison
for the fixed-centre average \(f^0\).

## Statement

`SpecialComparisonStatement` concerns a connected reductive group over a
number field with a twisted inner form chart, quasi-semisimple origin and
`SplitRegular` twist. Fix an elliptic special point \(q\), a model for
its stable centralizer, a torus resolution and an enlargement with the
Tamagawa volume `dx`. Take a continuous circle character \(\omega\)
trivial on the rational group and a smooth compactly supported test
function \(f\). The assertion `dx.Comparison` is required both for
\(f\) and for its average with any compatible Haar measure on the
positive twisted centre.

For each such function the special sum over all characters with bracket
\(\omega\) must be summable. A nonzero value implies the existence of
an elliptic rational point with special prenorm \(q\). For **each**
such point, any torus resolution and any normalized homogeneous volume,
the rational orbital integrals over the matching characters must have
sum equal to the special sum. The `HasSum` conclusion includes convergence.

## Reduction proved in the module

`Volume.comparison_of_summable` assumes summability for the function at
hand, `SpecialObstructionStatement`, `SpecialSpaceStatement`,
`LanglandsCriterionStatement`, `RationalTransportStatement`,
`AdelicAbelianizationStatement`, `SpecialBracketStatement` and
`SpecialMeasureStatement`.

* `Volume.prenorm_of_nonzero` gives a rational point in the nonzero case.
  The split-component comparison in `RationalTransportStatement` makes
  that point elliptic.
* Given a rational preimage and a witness for the prenorm, the same
  statement supplies the isomorphism on adelic-class cohomology.
  `matches_iff` tests compatibility on the two ambient abelianizations
  of every adelic group element. `rationalFibre` restricts character
  pullback along the isomorphism to an equivalence between the full
  sets of matching characters. This works also for empty fibres.
* `pairing_rational` uses the class comparison on corresponding
  transporters. With the measure comparison, `Volume.orbital_rational`
  gives equality term by term. `rational_sum` reindexes a convergent
  series along `rationalFibre` to obtain the claimed `HasSum`.

Finally, `Volume.averaged_eq` specializes the conclusion for \(f^0\)
to the resolutions and measures used by `EllipticMeasures.characterSum`
in the pre-stabilized trace. Summability of the special series and the
hypotheses of the reduction remain separate mathematical inputs.
