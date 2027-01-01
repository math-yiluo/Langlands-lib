# Regularity under equisingular perturbation

`Langlands.TraceFormula.Local.arthurRegularity` proves
[`ArthurRegularityStatement`](ArthurRegularityStatement.md). The two
assertions concern the weight and discriminant factors in the formula for
weighted orbital integrals in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.2, printed pp. 185–186
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
They are regularity results for the [data in `ArthurWeighted`](ArthurWeighted.md).
The existence of the limit of orbital integrals in formula (2) is a separate question.

## Weights on the quotient

For any twisted Levi point $p$, let $H$ be the image in $G(F)$ of the
rational points of the identity component of its Levi centralizer.
`ArthurRegularity.continuous_weight` tests continuity on $H\backslash G(F)$
by pulling the function back along the quotient map. For the original Levi
this pullback is the hull volume for its heights. For every other Levi index
it uses the heights of the corresponding larger Levi. In either case
[`ParabolicHeights.isLocallyConstant_arthurWeight`](SemisimpleJ.md) gives
local constancy on $G(F)$ by right invariance under an open subgroup.
Hence the quotient weight is continuous and therefore Borel measurable.
This argument requires no equisingularity assumption on $p$.

## The determinant on a fixed quotient

For a family of endomorphisms $A_y$ of a finite-dimensional $F$-space $V$,
put $K=\ker(1-A_b)$ at the base point $b$. Suppose each $A_y$ fixes $K$
pointwise. Then $1-A_y$ induces an endomorphism $D_y$ of the single space
$V/K$. Lift each basis vector of $V/K$ to a vector $x_j$ and pull back the
coordinate forms to linear forms $\ell_i$ on $V$. The matrix entries of $D_y$
are $\ell_i(x_j)-\ell_i(A_y x_j)$. Thus continuity of all scalar coefficients
of $A_y$ gives continuity of $y\mapsto\det D_y$.

Suppose $\det D_b=\operatorname{movingDet}(A_b)\ne 0$. Near $b$ this
determinant stays nonzero and has constant residue-normalized absolute
value over the nonarchimedean field $F$. If $A_y x=x$, the class of $x$ lies
in the kernel of $D_y$, hence is zero by injectivity. This proves
$\ker(1-A_y)=K$ throughout that neighborhood. Consequently $\det D_y$
computes `movingDet` there. Taking the nonnegative square root of its
absolute value and embedding it in $\mathbb C$ gives the conclusion of
`ArthurRegularity.locally_constant`.

## Application to the twisted adjoint action

Write $j$ for the twisted Levi chart and $c(t)$ for the central perturbation.
Take $A_t$ to be the twisted adjoint differential at $j(c(t)s)$, with base
point $t=1$. Assume $M$ is connected reductive and $j(s)$ has an equisingular
semisimple model. By [`fixedTangent`](../../Endoscopy/SimultaneousTransfer/FixedTangent.md),
$K$ is the tangent image of the neutral ambient centralizer of $j(s)$.
Equisingularity places this subgroup in the Levi. By
[`infiniteFieldCenterComparison`](../../GroupScheme/Rational/InfiniteFieldCenterComparisonProof.md),
$c(t)$ is a point of the scheme center of $M$. Thus the twisted conjugation
automorphisms at $c(t)s$ and $s$ in $M$ agree. The intertwining identity
`leviSquare` shows that the ambient automorphism at $j(c(t)s)$ fixes that
neutral centralizer pointwise. Differentiating gives the kernel inclusion in
`ArthurRegularity.ker_le` for every $t$.

The chart $j$ is the Levi inclusion followed by right translation by a fixed
origin, so $t\mapsto j(c(t)s)$ is continuous. Composing with
[`RegularSlice.continuous_adjoint`](../../Endoscopy/SimultaneousTransfer/DiscriminantLemmas.md)
gives continuity of the scalar coefficients. At $1$,
[`TwistedSemisimple.movingDet_ne_zero`](../../Endoscopy/SimultaneousTransfer/AdjointPower.md)
uses ambient reductivity and finite geometric outer order to give nonvanishing.
`ArthurRegularity.discriminant` now applies the fixed quotient argument.
The equality of square roots holds on a full neighborhood of the identity
in the perturbation torus, including points on the root walls.
