# Normalizing the elliptic expansion for connected reductive groups

These are consequences of `ArithmeticExpansion`, `IndexComparison` and the
order formula of `InnerCocenterOrder`. The base field is a number field.
Fix a reductive matrix model, one auxiliary rational elliptic point with a
resolution, and an aligned torus with its norm marking. Use compatible
embeddings into this model for the endoscopic representatives. The
statements below are in the `MatrixPairing` namespace.

## One coefficient

`NormMark.connectedIndices` gives the restriction diagram at the chosen
point for any compatible norm marking. The extension of characters from
the auxiliary maximal torus and `splitMeasureStatement` supply the inputs
to `NormMark.indicesFor`. Assuming transport of automorphisms,
`NormMark.connectedWitness` obtains the comparisons of `IndexComparison`
from this diagram. It uses `connectedTamagawa` and applies
`shaOrder_of_connectedReductive` separately to the ambient group and the
endoscopic group.

`NormMark.connectedFormulas` then applies `ComparisonWitness.formulas`
using `ellipticIndex`. For the positive moving determinant $J$ of the
twist, the result gives $J=j$ in the matrix coordinates and
$$
  m.\mathrm{coefficient}(M,N)=c_{\mathrm{KS}}=J c_{\mathrm{MW}}.
$$
It also gives the formula after division by $J$ and the criterion that the
original coefficient equals $c_{\mathrm{MW}}$ precisely when $J=1$.

## Summing the coefficients

`NormMark.of_expansion` takes a single `EndoscopicExpansion.Identity` and
summability of the rational elliptic terms. For a family of norm markings
and transports, the witnesses above give compatibility for the whole
family. `NormalizedExpansion.convert` gives both identities and
summability assertions for the same functions and measures. The elliptic
trace includes $J$ and has the KS expansion. The rational sum without that
factor has the MW expansion. Split regularity comes from the auxiliary
rational pairing.

`NormMark.of_matching` starts instead with `EllipticStabilizationStatement`
and matching of the split-central translates of the fixed test functions,
under the system, representative, character and quasi-semisimplicity
hypotheses of `ArithmeticExpansion`. It gives both averaged matching and
the normalized identities. `of_arithmeticTests` replaces the family of
norm markings and transports by ambient markings, functoriality at each
index and character tests at a suitable arithmetic level for each
representative, assuming the parameter group is a Baire topological
group. These two applications of `ArithmeticExpansion` use the same order
and measure theorems as above, with `preCharacter` in the second case.
Neither result constructs transfers or proves elliptic stabilization.
