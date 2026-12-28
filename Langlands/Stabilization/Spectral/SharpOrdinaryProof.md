# Cancellation in the ordinary sharp average

`sharpOrdinary` implements the calculation of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, X.6.1(ii), p. 1221
and its unit specialization X.6.2(ii), p. 1223.

`OrdinaryCharacters.fixed` takes a representative of the translated
class. `sharpPoints` supplies the conjugate of each rational point, and
conjugation respects multiplication in the ordinary chart, so the
representative is left invariant under the indicated conjugate of the
compact. A nonzero operator trace supplies a nonzero vector in the
image of the integrated operator. Moving the action isometry through
the integral and changing variable by left translation proves that this
vector is fixed.

For a triplet whose constituents all have zero trace on every translate,
expand the row and the average to obtain zero. Otherwise the preceding
argument permits use of the spherical principal series description.
`SphericalPacket.same_average` uses transitivity to write the second
constituent as a translate of the first. Right translation by the inverse
element reindexes the sum on the sharp quotient and gives equal averages.
If \(r=0\) in the additive notation for \(R\), every vector in the
relative space is fixed. Regularity then forces this space to vanish,
contrary to the rank condition for a non-torus.

In `average_zero`, substitute the character expansion and factor out
the common average. The remaining sum over the dual of \(R\) vanishes
at \(r\ne 0\) by `AddChar.sum_apply_eq_zero_iff_ne_zero`.
Finally, left and right multiplication by subgroup elements preserve
membership, so the result applies to the characteristic function.
