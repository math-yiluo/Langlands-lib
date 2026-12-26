# From character restriction to the elliptic coefficients

This module combines the index calculation of Kottwitz–Shelstad, §6.4,
pp. 97–101, with the measure conventions in Labesse, §§V.1 and V.4,
pp. 521 and 528–529, and Mœglin–Waldspurger, VI.5.1 and VI.6.2,
pp. 693 and 706. It gives a conditional comparison for number fields in
`Type` and a conditional translation of the expansion across a whole
system of data.

## Hypotheses for a single datum

`CoefficientConversion.ComparisonWitness hG m C` relates the measurements
`m` on one elliptic endoscopic space to a global matrix model `C` of a
datum `U`. It requires all of the following.

* The endoscopic dual group has a diagonal Cartan. The rational characters
  of the original group pair with the character module of its dual centre
  as in `RationalPairing`, compatibly with the twist.
* `CentreDuality` holds on both connected groups. It compares adelic-class
  cohomology with torsion coinvariants and compares the localization
  kernels by character duality.
* A group of lifts maps onto the geometric automorphisms and generates the
  matrix automorphisms modulo the outer kernel. Membership in the inner
  subgroup agrees on the two sides.
* `ConormIdentification` identifies the endoscopic rational characters
  with the invariant characters of the original group, with equal
  logarithms on corresponding positive split points.
* At some rational elliptic point and some resolution, `RestrictionIndices`
  supplies injectivity of restriction on invariants, the exact diagram for
  the central quotient, and bijections for the degree-one cokernel and
  central overlap. In particular the witness requires a rational elliptic
  point. The auxiliary groups for the lifts and the diagram are in `Type`.

This module does not construct these witnesses. It uses the connected
Tamagawa, split measure and elliptic index statements explicitly. The
ambient matrix group must be a reductive model.

## Proof

`ComparisonWitness.orders` applies `invariants` to the two dualities and
the group of lifts. `ComparisonWitness.indices` uses `automorphismIndices`
to give positivity of the component order of the central quotient. The
integral pairing descends to the split lattice, and its adjointness gives
the identification needed by `restriction_comparison`. Replacing the
split determinant by the Jacobian via `SplitCoordinates.jacobian_eq` gives

\[
 J(L)\,|\pi_0(\mathrm{centralQuotient}(U))|
 = d(L)c(L,H)\,|\pi_0(\mathrm{overlap}(U))|.
\]

Independence of the degree-one index permits any stable measure system.
Here \(c(L,H)\) is the scalar for the actual split Haar measures.
`ComparisonWitness.formulas` uses `ks_iff`, `mw_iff` and `raw_eq_iff`
with positivity of that scalar and of the cohomological index. It gives

\[
 J(L)=j(\widetilde G)>0,\qquad
 a(E)=\iota_{\rm KS}=J(L)i_{\rm MW},\qquad
 a(E)/J(L)=i_{\rm MW}.
\]

The raw coefficients \(a(E)\) and \(i_{\rm MW}\) coincide exactly when
\(J(L)=1\).

## Expansion

`NormalizedExpansion.compatible_of_witnesses` applies the two calculations
pointwise. `NormalizedExpansion.of_matching` assumes
`EllipticStabilizationStatement`, a system of elliptic representatives,
a rational class transversal, and the test and translate matching conditions
of that statement. It chooses stable measures by the existence clause,
retains averaged matching, and uses `NormalizedExpansion.convert` on the
two summability assertions and the Labesse equality. Thus the elliptic
trace has the KS expansion, while the rational sum before multiplication
by \(J(L)\) has the MW expansion, with the same stable distributions and
transferred functions. `Identity.with_moving_haar` expresses the latter
normalization by pushforward of additive Haar measure. Split regularity
is explicit in the family theorem, including when the family is empty.
