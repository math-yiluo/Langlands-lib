# Integral restriction and the two period diagrams

Fix a matrix pairing $P$ and an ambient rational pairing $R$. At an
elliptic point $p$ let $I$ be the stable centralizer. The group
`P.characterForms` consists of integral forms on the cocharacters of
the marked torus satisfying the two tests of `mem_characterForms`.

`FormRestriction` is a geometric hypothesis. It gives a surjection
from these forms to the rational characters of $I$. Its kernel consists
exactly of the integral pullbacks along the quotient map $v$ of the
torus resolution. Pulling back $R$'s lattice functional by the split
projection and applying the surjection must agree with restricting the
original character to $I$.

The module derives the following constructions from this hypothesis.

* `FormRestriction.chars` descends `formClass` along the surjection.
  `integralClass_zero` identifies the two kernels, giving injectivity and
  preserving the range. On restriction from the ambient group the class
  is the split logarithm of the corresponding integral period, by
  `formClass_splitForm`. Surjectivity of `R.lattice` and the computation
  `splitLog_periods` identify the restricted range with the exponential
  kernel inside the split image.
* For a marked norm, a reductive matrix model and a diagonal Cartan of
  the endoscopic dual, `NormMark.torusPeriods` combines these results
  with the central lifts from `PeriodLifts` and the intersection formula
  `split_image` from `PeriodIntersection`.
* `NormMark.splitPeriods` uses the logarithms of `PeriodSplit` and the
  discrete periods of `PeriodLog`. The adjoint identity for `R.lattice`
  gives the twist difference on integral periods. `periodLifts_atLog`
  gives the same difference on logarithms of central lifts.

Finally `NormMark.hasDiagram` applies `restrictionIndicesOfPeriods` to
these two constructions. It assumes the split centre and measure
statements, elliptic measures, split regularity and an equivalence from
the range of the central projection to the degree-one cokernel of a
resolution at $p$. It gives the component diagram used in
`MatrixComparison`. Both the geometric restriction and the degree-one
comparison are inputs to this argument.
