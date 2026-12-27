# Compact support of the signed rational diagonal

`rationalDiagonal` applies `familyDiagonal` to `rationalKernel`. Thus it
uses the central average of the test and sums over all selected rational
parabolic points before any adelic radical integration.
`quotientRationalDiagonal` evaluates this function on representatives
of the canonical quotient by the rational group and split centre.

For a continuous compactly supported test, a continuous circle character
trivial on the rational group and canonical split centre, and a coarse
class, `rationalDiagonal_descent` gives a measurable function downstairs
with the prescribed pullback. Upstairs the sum is measurable and bounded
on compact sets. Local finiteness of the rational sum gives continuity
of each two-variable kernel. Rational conjugation preserves the class,
and split translations disappear in the central average and character.
These facts supply the hypotheses of `familyDiagonal_descent`.

With the based action transporting the parabolics and the automorphism
fixing the given pair, `rationalRelativeKernel_compact` bounds the
contributing norm-one points of the truncated Siegel sets by one compact
set $E$ in the adelic group. For fixed truncation parameters and fixed
compact test support bound, $E$ works for every lower parabolic, mask and
character. Indeed `rationalRelativeKernel_support` bounds the absolute
simple-root coordinates. The Siegel height estimate bounds the matrix
height of a closed embedding in terms of these coordinates. This height
is proper and at least one, so its inverse image of the resulting closed
bounded interval is compact.

`quotientRationalDiagonal_integrable` assumes a Siegel covering and the
relative Siegel partition. At all sufficiently deep parameters and under
the descent hypotheses above the quotient support is contained in the
image of $E$. To see this, take the norm-one projection of a representative.
If the sum is nonzero, `familyExpansion` gives a nonzero relative summand.
The Siegel indicator allows a further translation by a rational parabolic
point into the truncated Siegel set. Invariance of the product of the
indicator and relative sum preserves nonvanishing. This gives a point
in $E$ with the original quotient image. Compactness of the image and
boundedness on $E$ now give compact support and a global bound. The
canonical measure is finite, which gives integrability.

These are internal consequences of cancellation for the periodized
rational kernel. The result makes no identification with the twisted
Levi sum in Labesse–Waldspurger, arXiv:1204.2888, Appendix A (x).
