# Matching affine axes in general position

This is a geometric reduction for the inducing families in Arthur,
*A stable trace formula. I. General expansions*, §3, pp. 45–46. It
uses the affine parameter hypothesis of `AffineParameters` to compare
the families retained in `ConullInduction`.

`General` requires a singleton multiset equal to the chosen branch.
It also requires that whenever the value of a chart at the current
twist belongs to the image of another chart, its entire image is
contained in that image. The latter condition holds almost everywhere
by `ae_inclusion`. `exists_conull` uses measurable null supersets of
the exceptions on the individual axes to obtain domains in general
position simultaneously for all Levis.

Suppose the parameters are radial, so the squared norm in a chart at
\(x\) is \(t^2+\|x\|^2\). If two retained inductions have a common
constituent, choose charts that give its parameter. General position
on both axes gives both inclusions of images. The origins agree by the
radial norm formula. In `matching` the transition between the two
charts is constructed by choosing a preimage under the second chart.
Subtracting the common origin and using injectivity proves linearity.
Equal parameter norms give preservation of norms, and equality of the
images gives surjectivity. Thus the two twists correspond under a
linear isometry identifying the whole charts.

If the space of every proper Levi below \(N\) is distinct from that of
\(N\), `no_proper` excludes a retained proper occurrence of a discrete
class on \(N\). The diagonal occurrence is always retained, and matching
to its zero relative space would force the other relative space to be
zero as well. Orthogonal decomposition would then give equality of the
Levi spaces. Consequently `coefficient_diagonal` identifies the
coefficient for the retained families with the grouped discrete
coefficient at such a class. Identifying the transition isometries of
positive-dimensional families with Weyl actions needs further input.
