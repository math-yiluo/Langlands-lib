# Descent for the Borel subtraction on GL₂

`GLTwo.descentStatement` proves [DescentStatement](GLTwoDescent.md): from
[CentralAverageStatement](Central.md),
[ParabolicDescentStatement](Descent.md),
[DiagonalDescentStatement](Diagonal.md) and
[CutoffStatement](GLTwoCutoff.md) it derives the radical average and the
quotient descent for split $\mathrm{GL}_2$ over $\mathbb Q$. Write $A$ for the
adelic points, $\Gamma$ for the principal subgroup, $B$ for its rational Borel,
$N$ for the adelic points of `radical` and $\Lambda$ for its rational
subgroup.

## The radical as a unipotent radical

`ParabolicDescentStatement` takes a closed immersion $j\colon U\to G$ of a
smooth, connected, unipotent group scheme, and its conclusions are about the
range of $j$. The proof takes for $j$ the unipotent radical of the Borel index
`blockIndex ℚ 2 (singletons 2)` of the standard parabolic family
`GeneralLinearStandardFamily.family ℚ 2`, composed with its parabolic
inclusion. The family field `isUnipotentRadical` supplies smoothness,
connectedness and unipotence. The lemma `range_radical` identifies the range of
this $j$ with `radical`. By `range_iU_comp_p_blockIndex` and
`blockUnipotent_blockShapeWeight` both are block unipotent subgroup functors.
The weight of the singleton block shape and the two-block weight of
$1+1=2$ define the same order on $\operatorname{Fin} 2$, which `decide`
checks. The conclusion of `ParabolicDescentStatement` is then transported along
this equality of ranges, after generalizing the closedness proof it depends on.

The same equality and `compactSpace_rationalQuotient_range_unipotent` make
$\Lambda\backslash N$ compact. With the closedness of $N$ from
`GeneralLinearBlockUnipotent.isClosed_adelicPoints`, the normalized quotient
measure $dq$ is a probability measure by
`normalizedRationalQuotientHaarMeasure_isProbabilityMeasure`.

## Hypotheses of parabolic descent

The descent is applied to $B$ with the identity twist, the trivial character,
the full central average $f^1$ and the full mask. Its hypotheses on $B$ and $N$
are $2\times2$ matrix calculations:

- An element of $N$ (rational or adelic) has diagonal entries $1$ and lower
  left entry $0$ (`mem_radical_iff`, through the affine point criterion of the
  block unipotent subgroup). An element of $\mathrm{GL}_2$ is upper triangular
  exactly when its lower left entry vanishes.
- The adelic matrices of $B$ are upper triangular, by the parabolic criterion
  of the singleton block shape. Conjugating an upper unitriangular matrix by an
  upper triangular one gives an upper unitriangular matrix
  (`conj_unitriangular`), so $B$ normalizes $N$.
- Through the rational Borel comparison in `CutoffStatement` and the
  identification of a principal element with its rational matrix, $\Lambda$ lies
  in $B$ and $B$ normalizes $\Lambda$.

The central average hypothesis, applied on the topological support of $f$,
gives a `KernelTest` with trivial central character and the finiteness of the
rational kernel on compact sets.

## Kernel formulas

The group kernel is a sum over $\Gamma$ that is finite on every product of
compact sets. It is therefore a locally finite sum of continuous functions,
hence jointly continuous, and its `HasSum` holds at every point. The Borel
kernel is continuous, and its integral formula over $\Lambda\backslash N$ comes
from parabolic descent. For each $n\in N$ the summand series of parabolic
descent has the sum $S(x,y,[n])$. With the trivial character and the full mask,
its terms are $f^1(x^{-1}pny)$ for $p\in B$.

## Diagonal descent of the difference

For every real $t$, `two_terms` applies `DiagonalDescentStatement` to a family
indexed by `Bool`: the full group $\Gamma$ with constant cutoff $1$ and
exponent $0$, and the Borel $B$ with `cutoff t` and exponent $1$. The coset
space of $\Gamma$ in itself has one point. Rational invariance of the group
kernel diagonal reduces its term to $K(x,x)$, so the modified diagonal is
$K(x,x)$ minus the Borel series. `CutoffStatement` supplies local boundedness
and invariance of the cutoff, its invariance under the canonical centre, and
finiteness on compact sets. The group kernel diagonal is invariant under
$\Gamma$ by reindexing the rational sum, and under the canonical centre because
that centre is central (`canonicalSubgroup_le_center`). The invariances of the
Borel kernel diagonal under $B$ and under the centre are conclusions of
parabolic descent. The conclusion gives the
`HasSum` of the Borel series for every section of $B\backslash\Gamma$, local
boundedness and invariance of the difference, and the measurable
`quotientDiagonal` with pointwise pullback.
