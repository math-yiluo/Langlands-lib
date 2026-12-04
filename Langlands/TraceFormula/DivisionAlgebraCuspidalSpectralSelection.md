# One division summand selected by the finite local characters

`exists_matchingCuspidalFiniteSpectra` takes the matching of cutoff
coefficients, `SupercuspidalCoefficientDivisionMatchingStatement`, as a
hypothesis. First choose a matching cuspidal factor using the finite family
of division summands in the common spherical and archimedean class. The split trace is
nonzero. A nonzero division trace at this place requires the local component
to be equivalent to the prescribed division partner.

Fix this factor and vary the tests at the remaining finite places. At the
second division place, the signed regular matching trace identity computes
the split character, and through the split charts the other local traces
agree. The two first-place traces become part of the coefficients of the
product identity on the remaining places. Character separation on the
regular division set follows from its density and finite dimensionality of
the smooth irreducibles there. At split places use separation on all tests.

Finite product separation shows that the coefficients of the summands with
all the remaining local matches sum to the nonzero split coefficient. Choose
one of these summands with nonzero coefficient. Its first-place trace is
nonzero, so the selector gives the match there as well.

At finite places outside the displayed set, the matching spherical Hecke
characters on the fixed lines determine equivalent representations in the
common matrix chart. Pulling back the equivalences gives the matches on the
actual local groups for the same summand.

## Intermediate results

The steps above are available as separate theorems.

- `isSeparatingOn_allowed`: at every finite place, the irreducible characters of the local
  division-side group are separated by the allowed tests, namely the tests supported in the
  regular locus of the division chart at the two division places and all tests at the split
  places.
- `divisionCharacter_mem`: the local characters of the summands of the division family are
  irreducible distributions.
- `hasSum_cuspidalMatchingFiniteProducts`: fix a cuspidal matching test pair at the first
  division place and arbitrary local tests at the remaining finite places, regular at the
  second division place. Over the summands in the common spherical and archimedean class,
  the sum of the coefficients times the products of the local characters at the remaining
  places of the displayed set equals `(-1)^r` times the split coefficient times the product
  of the characters of the matching local representations.
- `sum_filter_cuspidalMatchingCoefficients_eq`: in the same setting, with irreducible
  matching local representations, the coefficients of the summands whose local characters at
  all these places equal those of the matching local representations sum to that signed split
  coefficient. Finite product separation (`sum_filter_eq_of_product_identity`) gives it from
  the previous identity and the separation property.

`exists_matchingCuspidalFiniteSpectra` applies the last theorem to the supercuspidal
coefficient pair, whose split trace is nonzero.
