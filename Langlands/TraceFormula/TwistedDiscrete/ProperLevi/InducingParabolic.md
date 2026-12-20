# A common model for discrete induction

`InductionData F G` fixes a connected reductive group over a number field
(both in universe zero), a maximal compact subgroup of its adelic points,
a closed matrix realization and the differential data defining automorphic
forms. `InducingParabolic D M` adds a presentation of a parabolic with Levi
`M`, its radical and split and root data, a projection retracting the Levi
inclusion, and an Iwasawa decomposition with that compact. Two presentations
with the same `M` can be compared over the same embedded Levi when their
maps `l ≫ p` agree. Closedness of `p` gives `finiteTypeP`.

This is a grouping of the single-parabolic inputs to
`Langlands.Global.ImaginaryIntertwiningExistenceStatement`. Each presentation
includes the following measure choices.

* `μM` is Haar on the Levi and satisfies `IsIwasawaCompatibleMeasure` for
  the ambient Haar measure, probability on the compact, and unipotent
  measure of rational covolume one.
* `e` gives real parameter coordinates. The continuous compactly supported
  cutoff `β` is nonnegative with Lebesgue integral one. `measure` is
  `inducedL2Measure`, with density $β(H_P(m))δ_P(m)^{-1}$ in dual height
  coordinates against compact probability times the Levi quotient measure
  by rational counting measure. Equality of the two parabolics' cutoffs is
  unnecessary. Preservation of parameter measure under a change of charts
  is a separate condition on a pair.

`IsForm` is `IsSquareIntegrableInducedForm`, with automorphy, half-modulus
transformation on the split component and square integrability modulo it.
There is no cuspidality condition. `Space` is exactly `inducedHilbertSpace`,
the closed span of restriction classes. Its completeness follows from
closedness in the ambient $L^2$. `Represents h v` means almost everywhere
agreement of the class with $(k,m)↦v(mk)$, with the quotient representative
used by `inducedRestriction`.

`IsRightAction ρ` requires norm preservation, continuous orbits and the
restriction formula for every translate of each inducing form. It makes no
compact-finiteness assertion for those translates. The parameter is zero
and the half modulus has already been absorbed into the forms, so the
formula is ordinary right translation. An additional common unitary central
character twist is external to this predicate. The definition supplies
neither a construction of the action nor an existence theorem for the data.

## Origin and conventions

These definitions specialize the Library's `AdelicSpectralTransformSpaces`
for the comparison in Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.5.1, pp. 1204–1205 (PDF pp. 643–644),
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
There the transfer goes from $P$ to $u.P$, and the return operator acts
on discrete inducing data with a specified unitary split character.
Arthur, *An introduction to the trace formula*, §7, pp. 33–35 (PDF pp. 45–47),
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`,
uses the half modulus in the action and states Theorem 7.2 for standard
parabolics over the rationals. Multiplying his function by
$e^{ρ_P(H_P(\cdot))}$ gives the above action convention at zero. The
present general number field and independently presented parabolics come
from the Library's global induction definitions.
