# The normalized constant term in Haar coordinates

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.3.1, pp. 56–57, use a map with the measure lines attached to the invariant
quotients. Here we specify its normalization **on tests** for a fixed twisted
Levi chart `P` and a continuous character `χ`. The integral is `LeviChart.constantTerm`
from `Basic`, following Waldspurger, *La formule des traces locale tordue*,
§5.4, p. 125. In particular the argument of the test is \(k^{-1}j(y)u k\)
and the weight is \(\delta_P(y)^{1/2}\chi(k)\).

## Coordinates

Write \(V,W\) for the two test spaces. The tensor products are algebraic over
\(\mathbb C\). With `Langlands.HaarLine.Mes` and `testCoord` from
`Langlands.Analysis.Local.HaarLine`, `inHaarCoordinates dg dm T` means
\[
  S_{dg,dm}=\operatorname{testCoord}_{dm}\circ T\circ
                \operatorname{testCoord}_{dg}^{-1},\qquad
  T: V\otimes\operatorname{Mes}(G)\longrightarrow W\otimes\operatorname{Mes}(M).
\]
Thus the equation on tests says that \(T\) takes \(f\otimes dg\) to
\(f_{M,\chi}^{dg,dm}\otimes dm\) simultaneously for all positive Haar
normalizations. Indeed, changing \((dg,dm)\) to \((a\,dg,b\,dm)\) multiplies
the inverse input coordinate by \(a\) and the output coordinate by \(1/b\).
This gives exactly the factor \(a/b\) in `ConstantTermMesStatement`.
Continuity is stated for the coordinate maps \(S_{dg,dm}\).

## The two assertions

Both assertions use Hausdorff twisted spaces over second countable locally
compact Hausdorff groups with their Borel structures. They require existence
and uniqueness of a complex-linear \(T\) with the above equation and continuity
in every coordinate.

* `SchwartzMesStatement` uses `SchwartzBruhat X` and `SchwartzBruhat Y` and
  assumes that `P.modulus` is locally constant. `schwartzTopology` uses all
  complex seminorms. This is the locally convex inductive limit topology
  for compactly supported locally constant functions. Indeed, take the spans
  of indicators of finite families of disjoint compact open sets. Common
  refinements give a directed system. A locally constant function with compact
  support has finitely many nonzero values by compactness, and each nonzero
  fibre is compact open. Thus the system exhausts the space. Every seminorm
  restricts continuously to each such finite-dimensional span, giving the
  stated topology. In particular pulling back a seminorm by a linear map
  gives another defining seminorm.
* `ManifoldMesStatement` uses finite-dimensional real Lie groups, smooth
  twists and smooth Levi inclusion. Choose any origins in the twisted spaces.
  Tests on the groups are `ManifoldTestFunction` with `WeightedReal.testTopology`.
  The input on the ambient twisted space is the test composed with the inverse
  left orbit chart. Evaluate the output at \(m\) by taking the normalized
  constant term at \(m y_0\). The uniqueness assertion fixes these origins.

`TestMeasuresStatement` is their conjunction. These statements concern compact
smooth tests before passage to the orbital quotient. They impose no independence
of the test itself under varying the parabolic or compact subgroup.
