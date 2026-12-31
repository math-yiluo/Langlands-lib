# Recovery of the equisingular weighted integral

`Langlands.TraceFormula.Local.arthurRecovery` proves `ArthurRecoveryStatement`.
The recovery identity comes from Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.2, pp. 185–186, formula (2) and the
discussion following it. Here the field is nonarchimedean of characteristic
zero. We assume equisingularity at the full point, the equality `h` of the
ambient neutral rational centralizer with the embedded Levi stabilizer, and
`Q.roots = ∅`. The proof separates evaluation at one from passage to the limit.

## The surviving term

Every product in `arthurFamily` is empty, so the family is constant with
value one. To compute its coefficient for a Levi space \(L\),
`ArthurRecovery.leviCorrection_const_one` chooses \(x\in a\) representing
\(L\) and considers the face `posSet R x`. The lemma
`CorrectionMatrix.face_roots` identifies the roots used for the correction
with the Levi roots of this face. Their common kernel is \(L\), by the
description of these roots as the roots vanishing on \(x\).
`CorrectionMatrix.constant_number` therefore gives coefficient one if
\(L=a\) and zero otherwise. Taking \(L_0\) to be \(a\) itself,
`ArthurRecovery.single` reduces the finite sum to `perturbedJ` for \(L_0\)
at every torus parameter \(t\).

## Evaluation at one

`ArthurRecovery.integral_one` transports the orbit measure along `h`.
After identifying the subgroups, it suffices to compare the quotient
densities on representatives \(x\). Since `X.cen 1 = 1`, the orbit of the
perturbed point at one is the original orbit. The two character factors
use the same test for triviality on the stabilizer. If that test fails,
both weighted orbit functions vanish. Otherwise both evaluate to the
character at \(x\) times the test function at the twisted conjugate.
The weight for \(L_0\) is the same Arthur weight of the negative heights
with Euclidean volume as in `centralizerDensity`. This gives equality of
the integrals. The identity `X.cen 1 = 1` also removes the perturbation
from the semisimple part `J.s` in the discriminant. This proves the value
at one without the additional limit hypotheses.

## Convergence on the fixed quotient

`ArthurRecovery.tendsto_integral` works for each fixed Levi \(L\). Write
\(d_t(q)\) for its density on the quotient with measure `m.ν`.

* For fixed \(t\), continuity of the character and of twisted conjugation
  gives a continuous weighted orbit function by descent to the quotient
  (or the constant zero function). Multiplication by the measurable
  quotient weight gives measurability of \(d_t\).
* For fixed \(q\), choose a representative. The central perturbation,
  multiplication, the chart map, twisted conjugation and the test function
  are continuous. The character and weight are fixed, so \(d_t(q)\) tends
  to \(d_1(q)\) as \(t\) tends to one off the root walls.
* Compact support gives a bound \(\lVert f(y)\rVert\le A\) pointwise. Apply
  `PerturbedDomination` to the compact set `tsupport f` to obtain a
  nonnegative integrable \(\Phi\). Eventually along this filter, for every
  \(q\), the bound \(\lVert d_t(q)\rVert\le A\Phi(q)\) follows from the
  bound on the character times the absolute weight when the conjugate
  belongs to the support. Outside the support the density vanishes.

Second countability of the field supplies the countability needed for
`tendsto_integral_filter_of_dominated_convergence`. Apply the resulting
integral limit at \(L_0\), identify the integral at one as above and
multiply by the assumed limit of the square root of the discriminant.
The single-term identity then gives the asserted limit of `arthurSum`.
Finally, the nonvanishing condition on the characters of nonzero restricted
roots lets `arthurApproach` show that the approach filter is nontrivial.
`Tendsto.limUnder_eq` identifies `arthurWeightedJ` with this limit.
