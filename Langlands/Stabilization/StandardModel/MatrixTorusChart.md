# Monomial matrix tori and regular charts

`isMatrixTorus_iff_chart` compares the two descriptions of a complex matrix
torus in `MatrixTorusConjugacy` and `SigmaStatement`. It is an internal
coordinate calculation for the maximal tori used in Arthur, *Unipotent
Automorphic Representations: Global Motivation*, §8, pp. 54–55 and 60–66.
It also identifies the two maximality conditions by inclusion in a fixed
subgroup. No ambient connectedness or reductivity hypothesis is needed for
these equivalences.

## From a monomial image to a chart

Suppose $T$ is the image of

$$
 z\longmapsto p^{-1}\operatorname{diag}(z^{a_1},\ldots,z^{a_n})p,
 \qquad z\in(\mathbb C^\times)^d.
$$

`MatrixTorusChart.param` is this homomorphism. The $(i,j)$ entry is a sum
of the characters $z^{a_k}$ with coefficients $(p^{-1})_{ik}p_{kj}$.
Consequently `LaurentImage.torus_range` gives a chart on its image. The
membership equivalence in `MatrixTorusChart.mem` identifies that image with
$T$. This proves `IsMatrixTorus.chart`. The original map can have a kernel,
so this direction asserts existence of a chart and makes no identification
of its rank with $d$.

## From a chart to a monomial image

Fix the given chart $c$ and write $M(z)$ for the matrix of its point at $z$.
For a column vector $v$, the entries of $M(z)v$ are Laurent polynomials by
`WeylCoordinates.entries`. Writing their coefficients as vectors on a common
finite support gives `orbit`, the identity

$$
 M(z)v=\sum_{a\in S}z^a b_a.
$$

For each $t$, compare $M(t)M(z)v$ with $M(tz)v$. The difference has coefficients
$M(t)b_a-t^a b_a$. In `coefficient`, distinct exponents give distinct monoid
homomorphisms by `WeylCoordinates.character_inj`. Linear independence of those
homomorphisms, applied in each row, forces every coefficient to vanish. Thus
each $b_a$ is a simultaneous weight vector. Evaluating at $z=1$ gives
$v=\sum_a b_a$, proving the spanning assertion `eigen`.

Choose a basis from these vectors and let $u$ have the basis vectors as
columns. The column equations give $M(z)u=u\operatorname{diag}(z^{a_i})$.
`MatrixTorusChart.diagonal` takes $p=u^{-1}$. This identity holds at every
point of the **original chart**, with its original coordinates. Surjectivity
of the chart and cancellation of conjugation give the two implications of
`TorusChart.isMatrixTorus`.

## Maximality

`isMaximalMatrixTorus_iff_chart` applies the equivalence both to $T$ and
to each larger torus in the ambient subgroup. For `BasedTorus G` this
subgroup is $G^0$. The resulting `BasedTorus.isMaximalMatrixTorus` supplies
the torus hypothesis of `MatrixClosure.exists_isMaximalTorus` for $G^0$
when that subgroup is algebraic. The separate problem of matching a scheme
character to a given chart exponent requires pointwise character evaluation.
