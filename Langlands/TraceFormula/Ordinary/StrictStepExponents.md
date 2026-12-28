# Strict decay and mixed exponents

Fix a maximal split torus, a generic cocharacter and a local finiteness
datum `g`. Write $P_J$ for the standard parabolic indexed by $J$ and
$\rho_J$ for its half-modulus parameter. `StrictStepLabel` isolates the
condition on one raw parameter $\lambda$ in `StrictOrbitBound`. At every
positive split lift $x$ of a step $g.t(\alpha)$ with $\alpha\notin J$,
we require
$$
|x^\lambda| < |x^{\rho_J}|.
$$
The condition is vacuous for the full group.

The two results are derived from the torus coordinates and parabolic
comparison used in the truncation formulas. They use the reflection data,
minimal Iwasawa compact and bijective restriction map that enter these
identifications.

* `exists_strictStepLabel` constructs a parameter suitable for a zero
  summand, even if the constant term vanishes identically. In the coordinates
  of `localFinitenessTorusCoordinates` the height of the step at $\alpha$
  has positive $\alpha$ coordinate and all other simple-root coordinates
  zero. For $\alpha\notin J$ this height belongs to the annihilator of $J$.
  Transport the sum of all simple roots from that space to the real
  character dual of $P_J$ by `parabolicSpacesComparison`. The rational
  characters form a finite free lattice, so `realParameterPairing_surjective`
  represents this functional by a real parameter. Subtract its complexification
  from $\rho_J$. The pairing removed is positive at each required height.
* `StrictStepLabel.mixed_negative` takes any two such labels $\lambda,\lambda'$
  and any omitted root. `exists_orbitStep` supplies a lift. The step has
  norm one in the full group, so the full-group height projection vanishes.
  The resulting mixed exponent at the step height is the pairing of
  $\lambda+\overline{\lambda'}-2\rho_J$ with the character logarithm of
  the lift. Its real part is negative by the two strict inequalities and
  `complexParameterPairing_parameterConj`.

The sign assertion concerns the specified steps. It does not assert a sign
on the whole positive chamber.
