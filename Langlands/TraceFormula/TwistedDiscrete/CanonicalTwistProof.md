# Twisted trace on the discrete spectrum of the canonical quotient

Let $R$ be the right regular representation on $L^2([G])$ for the canonical measure of a
connected reductive group $G$ over a number field $F$. Write $D$ for `discretePart R`,
the closed span of the irreducible subrepresentations. This is `discreteSpectrum F G hG`
by definition. For an adelic automorphism $\theta$ satisfying the subgroup and measure
hypotheses of [CanonicalTwistStatement](SpecializationStatement.md), let
$U=I_\theta$ be pullback along the inverse automorphism of the quotient.

This is the trivial-character case of the covariance law in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, printed p. 1204
(`moeglin-waldspurger-2016-twisted-stabilization-2`). The calculation concerns the
ordinary discrete spectrum in the distinction made on p. 1203. The additional terms
from proper Levi subgroups on pp. 1204–1206 lie outside this calculation.

## Commuting with the integrated action

For a Haar-integrable $f$ on $G(\mathbb A_F)$, `canonicalIntegratedAction_mem_bicommutant`
shows that $X=R(f)$ commutes with every bounded complex-linear operator $Y$ that
commutes with all the $R(g)$. Fix a vector $x$. The orbit $g\mapsto R(g)x$ is continuous
by `continuous_canonicalL2RightAction_orbit`, and `norm_canonicalL2RightAction` gives
$\|f(g)R(g)x\|=|f(g)|\,\|x\|$. Thus `isometricActionIntegrand_integrable` gives Bochner
integrability. Expanding `L2Factorization.canonicalIntegratedAction_apply` and using
`ContinuousLinearMap.integral_comp_comm` yields

$$
X(Yx)=\int f(g)R(g)Yx\,dg
     =\int Y\bigl(f(g)R(g)x\bigr)\,dg
     =Y(Xx).
$$

The middle equality uses the commutation hypothesis and complex linearity pointwise.

## Covariance and the trace

`canonicalL2BoundedRightAction` agrees by definition on vectors with
`canonicalL2RightAction`. Reading `canonicalTwistIsometry_rightAction` in reverse gives
$R(\theta g)U=UR(g)$, precisely `TwistCovariant` for the character $1$.
By `canonicalTwistedIntegratedAction_eq`, the twisted test operator is $XU$.

Suppose that $X|_D$ has finite-dimensional range in the ambient Hilbert space.
The proof of `canonicalTwist` applies [`finiteRankStatement`](FiniteRankProof.md) to the
norm-preserving $R$, the covariance just proved and the bicommutant property of $X$.
It gives trace class of the compression $(XU)_D$ and finiteness of the set of **all**
isotypic parts $E$ on which $X$ acts nontrivially. Here $T_W$ denotes orthogonal
projection to $W$ after applying $T$ to a vector of $W$.

The first clause of [`discreteTwistedTrace`](DiscreteTwistedTraceProof.md)
uses this trace-class conclusion to give the unconditional sum `HasSum`

$$
\operatorname{tr}((XU)_D)
=\sum_{E\, :\, U(E)=E} \operatorname{tr}((XU)_E).
$$

Only the fixed isotypic parts occur in this sum. On each such part, $X|_E=0$
implies $(XU)_E=0$, so only finitely many summands can be nonzero.
