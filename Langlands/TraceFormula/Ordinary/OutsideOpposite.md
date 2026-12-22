# Reflection for opposite normalizing factors

`Langlands.TraceFormula.Ordinary.OutsideOpposite` gives a sufficient local criterion for using conjugate partial ratios in the chamber family of James Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.8) and Lemma 3.2, pp. 42–45. The argument below derives the criterion and the change of sign in the real parameter from the Euler factors.

## Local criterion

`EulerBlock.Opposite B C` requires the same residue cardinality, opposite twist scales and the polynomial identity \(p_C(\bar z)=\overline{p_B(z)}\). Since the scale changes sign, the two arguments at \((s,t)\) and \((\bar s,t)\) are complex conjugates. The same holds for the factors, and therefore the ratios at 0 and 1 are conjugate for the same real coordinate \(t\).

For matrix blocks the determinant of \(1-zA\) is unchanged by similarity, as follows by taking determinants of the intertwining equation and cancelling the nonzero determinant of the intertwiner. `opposite_of_conjTranspose` applies this observation to a matrix similar to the adjoint of \(A\). In `opposite_of_dual` the second matrix is similar to the transpose of the inverse and the inverse is similar to the adjoint. The proof also uses invariance of determinant under transposition. These similarity conditions are hypotheses on the matrices.

## Partial products and estimates

`PartialL.reflect` takes the opposite scale and the value \(z\mapsto\overline{F(\bar z)}\). Reflection preserves analyticity by the local complex differentiability criterion. Applying this to the analytic function obtained after multiplying by a power of the local parameter proves meromorphicity. Reflection carries regular points of the two vertical lines to regular points for the opposite scale.

`HasEulerProduct.reflect` maps the product on the convergence half-plane by continuous conjugation. Uniqueness of meromorphic germs and continuity on the common regular domain give `HasEulerProduct.opposite_ratio` for independent continuations. This step uses no growth condition.

`PairedProducts` records both products, the local criterion at each included place and the sign condition for the two global scales. `PairedProducts.extends_paired` identifies the regular coefficient formed from `pairedRatios` with `partialCoefficient` by local equality of the ratios on the open joint domain. Thus finite order of the positive partial functions suffices for the real analytic continuation and weighted integrability. `PairedProducts.limit` identifies its values at regular parameters with the off-wall limits for the family built from both signs. The construction assumes the meromorphic continuations and does not derive the local similarity conditions or finite order from automorphic data.
