# Inputs to convergence on the special adelic space

`SpecialOrbitalReductionStatement` is an internal reduction of the geometric
and convergence assertions in `SpecialOrbitalStatement` for the integral
of Labesse, *Stable twisted trace formula*, §V.3. It states a sufficient
set of hypotheses. The individual hypotheses below are separate mathematical
assertions, with no claim here that Labesse states them in this form.

Work over a number field with a connected reductive group, a twist with
quasi-semisimple origin and `SplitRegular`, a special point, its stable
model, resolution and connected enlargement `P`. No rational prenorm or
strong regularity is assumed. `SpecialSpaceStatement` supplies `P.Descent D`,
so the endpoint and the relative class are defined on the special space.
For an inner model `Y` of the enlargement and an admissible representative
`x`, write \(i_x\) for `Y.orbitSpace` from the stabilizer quotient
`Y.Orbit x`. The definition in `InnerOrbit` sends the coset of \(g\) to
that of `Y.acts x g`. The Tamagawa condition in `SpecialMeasure` gives open
orbit charts and `SpecialMeasureStatement` supplies regularity.

## Properness

* `SpecialOrbitMapStatement` gives closedness of the image of
  \(f_x=\mathrm{endpoint}\circ i_x\) in the adelic group and properness of
  \(f_x\) as a map onto that image with the subspace topology. The map may
  have nontrivial fibres.
* `SpecialOrbitFinitenessStatement` asks for finitely many admissible
  representatives whose orbits cover the inverse image of each compact
  set. It bounds the orbits needed, allowing infinitely many points in one
  orbit. Together these two assertions allow a finite union of compact
  preimages to compute the full inverse image.
* `SpecialEndpointLogStatement` asks for one vector \(v\) in the real dual
  of the rational characters such that every endpoint logarithm differs
  from \(v\) by a vector in the image of `splitDifference θ`. This is the
  hypothesis used by `Kappa.proper_centre_mul` to recover the fixed positive
  central coordinate of \(z\delta_a\). The same \(v\) works across all orbits.

## Weights

* `SpecialLocalSignStatement` requires existence and uniqueness for
  `OrbitalSign.finite` and `OrbitalSign.real` at every corresponding place
  of each endpoint. `SpecialSignSupportStatement` says that only finitely
  many finite places fail to have sign one, with the exceptional set allowed
  to depend on the point. These are the local inputs for the product in
  `OrbitalSign.HasSign`, where complex places contribute one.
* `SpecialOrbitSignStatement` transports each local sign witness between
  any ordered pair of points of a single quotient orbit. This makes the
  product constant on open orbits.
* `SpecialOrbitCharacterStatement` requires continuity of
  \(g\mapsto\kappa([i_x(\bar g)])\) on the adelic group of `Y.B` for every
  character in `R.K`. The quotient topology and the open charts then give
  continuity on the whole special space.

The conclusion includes both properness assertions, uniqueness and existence
of the product sign, its local constancy, continuity of the pairing and the
`Good` conditions for a test and for each permitted fixed central average.
The latter conditions are continuity, compact support and integrability of
the weighted integrand on the special space.
