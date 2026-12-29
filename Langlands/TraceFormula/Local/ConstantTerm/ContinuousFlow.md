# Smoothness of continuous one-parameter subgroups

`Flow.smooth` derives smoothness for a continuous homomorphism from the
additive reals into a finite-dimensional Hausdorff real Lie group with
boundaryless model. [SmoothHom](SmoothHom.md) applies this result to the
images of one-parameter subgroups under a continuous homomorphism.

The proof uses the [exponential and its one-parameter subgroups](../../../Geometry/Manifold/BoundarylessExponential.md).
Rescaling time by $s$ in the integral curve through the identity for $v$
gives an integral curve for $sv$ with the same starting point. Uniqueness
at time one gives `exp_smul`, which identifies $\exp(sv)$ with the value
at $s$ of the subgroup for $v$. The lemma `exp_chart` applies the inverse
function theorem in an extended chart at the identity, as in
[BoundarylessOneParameterGeneration](../../../Geometry/Manifold/BoundarylessOneParameterGeneration.md).
The differential in the chart is the identity at zero. Composing the
resulting local homeomorphism with the inverse chart gives an open partial
homeomorphism $q$ agreeing with $\exp$ near zero.

For the given continuous subgroup $g$, write $L(t)=q^{-1}(g(t))$ near zero.
Choose $a>0$ small enough that at every $t_n=a2^{-n}$, the value $g(t_n)$
belongs to the target of $q$ and $2L(t_n)$ belongs to its source. Then
\[
  \exp(2L(t_{n+1}))=g(t_{n+1})^2=g(t_n)=\exp(L(t_n)).
\]
Injectivity on the source gives $2L(t_{n+1})=L(t_n)$, hence
$L(t_n)=2^{-n}L(a)$. Thus $s\mapsto g(as)$ agrees with the smooth
subgroup $s\mapsto\exp(sL(a))$ at every $2^{-n}$. The lemma
`eq_of_halves` shows that their equalizer is an additive subgroup of
$\mathbb R$ containing arbitrarily small positive numbers, so it is dense.
It is also closed by continuity and the Hausdorff property. Consequently
$g(t)=\exp((t/a)L(a))$ for every real $t$, giving smoothness.
