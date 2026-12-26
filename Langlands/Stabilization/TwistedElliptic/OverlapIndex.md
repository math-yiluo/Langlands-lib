# The kernel of restriction and components of the central overlap

For a map \(r:X_\sigma\to Y\) of abelian groups, let
\(b:X^\sigma\to X_\sigma\) be the natural projection. Assume that
\(rb\) is injective and that \(b\) has finite index. In the setting
of [SplitPeriods](SplitPeriods.md), `SplitPeriods.overlapEquiv` gives
a bijection
\[
 \ker r \simeq \pi_0(O),\qquad
 O=(Z(\widehat G)^\Gamma)^\circ\cap Z(\widehat H).
\]
The comparison is the one used to finish the calculation of (6.4.14)
in Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §6.4,
pp. 100–101. Here the proof uses logarithms and integral periods
directly. The implemented bijection is an equivalence of types.

## Computing the bijection

Use the split logarithm space \(V\), exponential \(p=\exp\circ q\),
period embedding \(j:X\to V\) and linear difference \(d\) of
`SplitPeriods`. Take \(t\in O\) and choose \(v\) with \(p(v)=t\).
Then \(q(dv)=0\), so \(dv=j(x)\) for some \(x\in X\).
The equality \(q(j(x))=i(r([x]))\) and injectivity of the character
coordinates \(i\) give \([x]\in\ker r\).

The component of \(t\) is trivial exactly when \(p(v)=p(w)\) for a
\(w\in\ker d\), by `exp_overlap_component`. This means \(v-w=j(y)\)
for some \(y\), hence \(x=\sigma y-y\). Conversely if
\(x=\sigma y-y\), then \(w=v-j(y)\) has the required properties.
Applying this test to differences shows that the class \([x]\)
depends only on the component and distinguishes any two components.

For surjectivity take \([x]\in\ker r\) and put
\(n=[X_\sigma:b(X^\sigma)]\). Then \(n[x]=b(y)\) and \(rb(y)=0\),
so \(y=0\). Thus \(nx=\sigma z-z\) for some \(z\in X\).
The vector \(v=j(z)/n\) satisfies \(dv=j(x)\), and \(p(v)\) belongs
to \(O\) and gives the desired component. This argument uses the full
coinvariants, including torsion.

## Specialization to an elliptic point

`restrictionIndicesOfPeriods` constructs the diagram in
[RestrictionComparison](RestrictionComparison.md) for the actual
centralizer restriction of an elliptic point and a chosen resolution.
Its target for the projection is `CentralComponents (fixedG L)`.
The construction uses the reductive model and diagonal Cartan
hypotheses of [CentralLift](CentralLift.md), `GlobalData`, a twist
compatible identification of rational characters with the dual of the
split lattice, split regularity, the split centre and measure statements,
and `EllipticMeasures`. It derives injectivity from
[FixedRestriction](FixedRestriction.md) and finite index from
`invariantProjection_transpose` and positivity of the moving determinant.

The boundary and exactness come from [PeriodBoundary](PeriodBoundary.md).
The geometric realizations `TorusPeriods` and `SplitPeriods` remain
inputs, as does a bijection from the image of `CentralDifference.projection`
to `R.DegreeOneCokernel`. The latter is the order comparison required
from degree-one duality.
