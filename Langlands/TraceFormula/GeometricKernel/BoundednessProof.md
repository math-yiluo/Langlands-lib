# A uniform bound from the signed relative kernels

`Langlands.TraceFormula.GeometricKernel.Adelic.boundedness` proves
[`BoundednessStatement`](Boundedness.md). The threshold $c$ is the one
supplied by [`ExpansionStatement`](Expansion.md) with `CutoffBoundsStatement`,
the Siegel covering and the relative partition. It is chosen **before**
the truncation parameter $p$, character $\omega$, test $f$ and restriction
$s$. Once every simple root has value at least $c$ on $p$, the remaining
estimates impose no further regularity condition. The bound on the diagonal
may depend on these four choices.

## Representatives and the signed sum

Write $x=z x_1$ with $z$ in the positive split centre and $x_1$ in the
norm-one group, using `exists_canonicalSubgroup_mul_projection`. By the
assumed central invariance, $k(x)=k(x_1)$. The rational parabolic invariance
of the individual diagonals lets us apply the expansion at $x_1$. For each
ordinary standard parabolic $Q$, put

$$
W_Q(y)=F^Q(y,p)L_{Q,s}(y,p),\qquad
R_Q(\delta)=W_Q(\delta_{\rm out} x_1),
\qquad \delta\in Q(F)\backslash G(F).
$$

Here $L_{Q,s}$ is `relativeKernel`, with the signs already included, and
$F^Q$ is `siegelIndicator`. The expansion gives $Q(F)$-invariance of $W_Q$,
finiteness of the support $J$ of $R_Q$ for this point, and
$k(x_1)=\sum_Q\sum_\delta R_Q(\delta)$.

For $j\in J$ the indicator is nonzero. By its definition, some
$t\in Q(F)$ puts $y_j=t j_{\rm out} x_1$ in the truncated Siegel set
$S^Q(T_1,p)$. In `activeRepresentative` we take $\gamma_j=t j_{\rm out}$.
This represents $j$, and $F^Q(y_j,p)=1$ by the identity translate. Thus
$R_Q(j)=W_Q(y_j)=L_{Q,s}(y_j,p)$ by invariance of the product. Also $y_j$
is norm one since `rationalSubgroup_le_normOneSubgroup` applies to
$\gamma_j$. The estimate below takes the norm of the entire signed sum.

## Counting and summability

Choose a closed matrix embedding of positive degree via
`affineLinearEmbeddingStatement` and `exists_positiveMatrixEmbedding_of_isClosedSubgroup`.
The latter uses `smoothDimension_spec` and `adelicDifferentialCommutator_of_smooth`.
Write $H$ for its scaled `adelicHeight`. The theorem
[`rationalAdelicHeightSummability`](../../Global/AdelicRationalHeightSummability.md)
gives $d\in\mathbb N$ with

$$
M=\sum_{q\in G(F)} H(q)^{-d}<\infty,
$$

where $H(q)$ uses the principal adelic image. The lemma `cosetBound`
restricts the sum to $J$. If $J$ is empty it is zero. Otherwise choose
$j_0\in J$ minimizing $H(y_j)$. For each $j$ choose a rational point
$q_j$ mapping to $\gamma_j\gamma_{j_0}^{-1}$. These preimages exist by
the definition of the rational subgroup. If $q_j=q_k$, their images agree,
so right cancellation gives $\gamma_j=\gamma_k$. Projecting to the coset
space gives $j=k$. This injection counts each rational point at most once,
without a uniform bound on $|J|$.

We have $q_j y_{j_0}=y_j$ in adelic points. Apply
[`siegelCosetSumDecay`](../../Global/ArthurSiegelCosetSum.md) at $y_{j_0}$
with comparison constant $1$ and requested decay exponent $0$. Its proof
uses `adelicHeight_mul_le` and `adelicHeight_inv` to obtain here

$$
H(q_j)\le H(y_j)H(y_{j_0})\le H(y_j)^2.
$$

The lemma supplies an exponent $m$ and a multiplier independent of $Q$ and
$x$. Its witnesses at these parameters are $m=d+(d+0)=2d$ and $M$ above.
[`RelativeDecayStatement`](RelativeDecay.md), applied at the supplied $m$,
uses orbit pairing, Siegel support, kernel growth and radical decay. The
assumed invariance of membership in $s$ under the twisted rational radical
allows this estimate at every $y_j$, with one $B\ge 0$ for all $Q$. For
the displayed witnesses the comparison is

$$
|R_Q(j)| H(q_j)^d \le |L_{Q,s}(y_j,p)|H(y_j)^{2d} \le B,
\qquad
\left|\sum_\delta R_Q(\delta)\right|
\le B\sum_{j\in J}H(q_j)^{-d}\le BM.
$$

The finite triangle inequality over the powerset of the simple roots
now gives the bound $\sum_Q MB$ on the full adelic group.

## Absolute sums

`cosetBound_enorm` extends the same estimate to an arbitrary family on
the cosets, with no finite support hypothesis. For each finite set of
cosets, apply `cosetBound` to the complex numbers given by the norms of
the terms on this set and zero elsewhere. The norm of their sum is the
sum of their norms. The constants and required height exponent do not
depend on the set. Taking the supremum of these finite sums in
$\mathbb R_{\ge0}\cup\{\infty\}$ bounds the full sum of extended norms.

## Relation to geometric convergence

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
`1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 9864–9921, Theorem 9.1.2 and its proof, use the relative partition
and integrate the absolute value after summation over the twisted upper
parabolics. The theorem there allows a threshold depending on the support
of the test. The pointwise estimate here is a sufficient auxiliary result
under the specified expansion and decay hypotheses. Its uniform threshold
comes from the quantifier order in the expansion. Integration and the
finite sum over classes are separate steps.
