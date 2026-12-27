# Ordinary branch of the section comparison

In Arthur, *A stable trace formula I*, §3, pp. 48–49, the relative integral
just before (3.15) includes the case where the intermediate Levi $K$ is
the ambient group $N$. In this case the second relative twist space has
one point of mass one, and the local term is an ordinary trace. This
module derives the corresponding `BranchCompression` for selected labels
of $M\le N$ from the following data.

* `LevelMeasures` requires a global central quotient measure compatible
  with the norm-one Haar measure and the given central measure. The set
  `levelSet` is measurable. The projection `placeClass` carries the
  restriction of this quotient measure to that set to the local central
  quotient measure with factor one (`AtLevel`).
* `DiagonalModel` identifies the local branch isometrically with the
  outside fixed subspace of the section space at the first twist. On
  elements central outside $V$, the embedded local action must agree with
  the global action up to the outside central character (`Localizes`).
  At zero, one chamber of the normalized operator family must act as the
  identity on this image.

For a root set $R$ with central space $Z$, every root vanishes on $Z$.
Thus the parabolic set there consists of the empty positive system and
its theta denominator is one. The origin belongs to the domain of
approach off the walls, so `inducedValue_central` evaluates the induced
limit there by restricting the filter to the origin. The empty positive
system extends to any fine chamber, and the extension of the zero
parameter is zero. The resulting value is the fine chamber value at zero.

For the subsystem of roots of $N$ the central space is `D.a N`.
`DiagonalModel.weight` applies this calculation to matrix elements,
using the family condition from chamber regularity. `DiagonalModel.action`
applies `Localizes.inner_lift`. The outside unit has inverse character
on central translates of the compact subgroup and cancels the character
from the representation. `FixedModel.compresses` now applies with scalar
one after `join_self_right` removes the trivial twist. Hence `diagonal`
gives the branch compression for almost every first twist in `P.axis h`
if the indicated models exist almost everywhere. The models and measure
identification are hypotheses.
