# Variation of the central average along the radical: proof

`Langlands.TraceFormula.GeometricKernel.GLTwo.oscillationStatement` proves
[`GLTwo.OscillationStatement`](GLTwoOscillation.md). Write $\psi$ for
`GeneralLinearGroupPoints.adelicHomeomorph ℚ 2`, which identifies the adelic
points of the group scheme with $\mathrm{GL}_2(\mathbb A_\mathbb Q)$, and
$f=\varphi\circ\psi$ for the pulled-back test. Continuity and compact support of
$f$ come from `CompactSmoothAdelicGLTest.continuous` and
`CompactSmoothAdelicGLTest.hasCompactSupport` composed with $\psi$.

The estimate follows the argument sketched in
[`GLTwoOscillation.md`](GLTwoOscillation.md) (from Labesse–Waldspurger,
*La formule des traces tordue*, `labesse-waldspurger-2012-friday-morning-seminar`,
file `1204.2888.tex`, lines 8617–8624 and 9443–9456). In the formal proof the
finite places are handled by finite absorption, which replaces a covering
argument by an explicit integer multiple. The file proves the steps below in
the general setting where they hold and specializes to $\mathrm{GL}_2$ over
$\mathbb Q$ at the end.

## Archimedean first-order bound

`ArchimedeanGL.exists_norm_sub_conj_blockUnipotent_le` takes a smooth
compactly supported function $f_\infty$ on $\mathrm{GL}_n(F_\infty)$, a compact
set $Q$ of conjugators and a compact set $\mathcal Z$ of $a\times b$ blocks with
$a+b=n$. It gives $M\ge0$ with

$$
\bigl|f_\infty(x\,q^{-1}u(sZ)q)-f_\infty(x)\bigr|\le Ms
\qquad(x\in\mathrm{GL}_n(F_\infty),\ q\in Q,\ Z\in\mathcal Z,\ 0\le s\le1),
$$

where $u(Y)$ is the block unipotent `GeneralLinear.blockUnipotent`. The matrix
$q^{-1}u(sZ)q-1$ is `conjNilpotent` of
[`Decay`](../../Automorphic/CuspidalL2/Decay.md), a square-zero matrix linear in
$s$. The mean value inequality `norm_sub_le_of_squareZero` of
[`UnipotentMeanValue`](../../Automorphic/CuspidalL2/UnipotentMeanValue.md)
bounds the difference by the size of the derivative along this direction.
Expand the direction in the basis `lieBasis`. Its coefficients are continuous
in $(q,Z)$, so their absolute values have a common bound $B$ on $Q\times\mathcal Z$,
and the coefficients for $sZ$ are $s$ times those for $Z$. The basis
derivatives `smoothDifferential` of $f_\infty$ are continuous with compact
support, so they are bounded by constants $C_k$. With $B$ and the $C_k$
replaced by their positive parts, this gives $M=B\sum_k C_k$.

## Level and uniform bound for adelic tests

`CompactSmoothAdelicGLTest.exists_level_uniform_conj_blockUnipotent` shows that
every $\varphi$ in `CompactSmoothAdelicGLTest K n` has an open subgroup $L$ of
$\mathrm{GL}_n(\mathbb A_{F,f})$ fixing $\varphi$ under right translation and,
for compact $Q$ and $\mathcal Z$ as above, a constant $M\ge0$ bounding the
variation of $\varphi$ under right translation by the archimedean element
$q^{-1}u(sZ)q$ by $Ms$. The proof is an induction over the span. For a tensor
$\alpha\otimes\beta$, the group $L$ comes from
`CompactFiniteGLTest.exists_openSubgroup_biInvariant` of
[`GeneralLinearTensorCuspidalHilbertSchmidtPositiveRank`](../GeneralLinearTensorCuspidalHilbertSchmidtPositiveRank.md).
An archimedean translation changes only the factor $\alpha$, so the bound is
the archimedean constant times a bound for $|\beta|$. For zero, $L$ is
the whole group and $M=0$. Sums use $L_1\cap L_2$ and $M_1+M_2$, and scalar
multiples by $c$ use $|c|M$.

## Conjugating the radical into the cusp

For an upper triangular $B\in\mathrm{GL}_2(R)$,
`GeneralLinear.inv_mul_blockUnipotent_mul_of_upper` gives
$B^{-1}u(Y)B=u(B^{-1}_{00}\,Y\,B_{11})$. The element `ray u` is
the positive diagonal with archimedean logarithms $(u/2,-u/2)$ and trivial
finite part (`PrimitiveAdelicHeight.positiveDiagonal_eq_ofInfinite`). By
`torInf_ray_inv_mul_blockUnipotent_mul`, conjugation by its archimedean part
multiplies the upper right entry by $e^{-u}$. Combining these,
`conj_blockUnipotent_ray` computes, for $b$ upper triangular and any $k$,

$$
(b\,a(u)\,k)^{-1}u(Y)(b\,a(u)\,k)
=k_\infty^{-1}u\bigl(e^{-u}(b_\infty^{-1})_{00}Y_\infty(b_\infty)_{11}\bigr)k_\infty
\cdot (b_fk_f)^{-1}u(Y_f)(b_fk_f),
$$

the first factor archimedean and the second finite.

## Uniform variation of the central average

`exists_norm_centralAverage_mul_sub_le` assumes `CentralAverageStatement`
([`Central`](Central.md)) and takes compact sets $S$ and $H$ in the adelic
points of a connected reductive group. It gives $\mu_B\ge0$ such that for
every continuous $f$ supported in $S$, every $w\in H$ and every $\varepsilon$
with $|f(xw)-f(x)|\le\varepsilon$ for all $x$, the central average satisfies
$|f^1(gw)-f^1(g)|\le\varepsilon\mu_B$. Let $S'=S\cup SH^{-1}$. The first part of
`CentralAverageStatement`, applied to $S'\cup S'H$, gives a compact set $B$ of
central elements, and $\mu_B$ is its Haar measure. If $g=ac$ with $a$ central
and $c\in S'$, invariance of the average under the centre reduces to $g=c$.
Then both integrands $z\mapsto f(zcw)$ and $z\mapsto f(zc)$ vanish off $B$, and
the difference of the integrals is at most $\varepsilon\mu_B$. Otherwise the
support clause of `CentralAverageStatement` shows that $f^1(g)$ and $f^1(gw)$
both vanish.

## The main proof

Given compact $C$, take $L$ from the level lemma with $a=b=1$. Apply the finite
absorption theorem `exists_nsmul_conj_blockUnipotent_mem` of
[`FiniteAbsorption`](../../Automorphic/CuspidalL2/FiniteAbsorption.md) to $L$ and the
compact set of finite parts of $\psi(c_1)\psi(c_2)$, $c_1,c_2\in C$. It gives an
integer $\delta\ne0$ with $q^{-1}u(\delta W)q\in L$ for all integral finite
$W$ and all such $q$.

**Representatives.** Let $\mathcal W$ be the set of adelic $1\times1$ blocks
whose archimedean entry lies in `archimedeanFundamentalSet ℚ`
([`ArchimedeanFundamentalSet`](../../Global/ArchimedeanFundamentalSet.md)) and
whose finite entry lies in `integralFiniteAdeles ℚ`
([`IntegralFiniteAdeles`](../../Global/IntegralFiniteAdeles.md)). It is
compact. The set $R$ consists of the radical elements whose
`GeneralLinearBlockUnipotent.adelicCoordinates` equal $\delta W$ for some
$W\in\mathcal W$, so $R$ is compact. For any $x\in N(\mathbb A)$,
`exists_matrix_decomposition` writes its coordinate as $\xi+\delta W$ with
$\xi$ rational and $W\in\mathcal W$. The coordinates on the quotient of
[`GeneralLinearBlockUnipotentQuotient`](../../Global/GeneralLinearBlockUnipotentQuotient.md)
are injective, and `matrixQuotientMap_rational_add` removes $\xi$. So the
element of $R$ with coordinate $\delta W$ lies in the coset of $x$.

**The set $D$.** Take $D=C\cup RC$, which is compact. If $y=b\,a(u)\,k$ with
$b,k\in C$ and $b$ upper triangular, then $n\in R$ is upper unitriangular, so
$nb$ is upper triangular and $ny=(nb)\,a(u)\,k$ belongs to `InSiegel D u`.

**The estimate.** Let $Q$ be the archimedean parts of $\psi(C)$ and let
$\mathcal Z$ be the image of $R\times C$ under the continuous map
$(n,b)\mapsto (b_\infty^{-1})_{00}Y(n)_\infty(b_\infty)_{11}$, where $Y(n)$
is the coordinate of $n$. Both are compact. The level lemma gives
$M$ for $Q$ and $\mathcal Z$. The compact set $H$ is the image of
$Q\times\mathcal Z\times[0,1]$ under $(q,Z,s)\mapsto q^{-1}u(sZ)q$, placed at the
archimedean component. `exists_norm_centralAverage_mul_sub_le`, applied to the
compact support of $f$ and to $H$, gives $\mu_B$. The constant of the statement is
$M\mu_B$.

For $y=b\,a(u)\,k$ and $n\in R$ with coordinate $Y=\delta W$, the conjugation
formula splits $y^{-1}ny$. Its finite factor is
$(b_fk_f)^{-1}u(\delta W_f)(b_fk_f)$, which lies in $L$ by the choice of
$\delta$, so it does not change $f$. Its archimedean factor $w'$ is
$k_\infty^{-1}u(e^{-u}Z)k_\infty$ with $k_\infty\in Q$, $Z\in\mathcal Z$ and
$e^{-u}\in[0,1]$ because $u\ge0$. Hence $f(x\,y^{-1}ny)=f(xw')$ for all $x$,
so the two central averages agree, and $|f(xw')-f(x)|\le Me^{-u}$. Since
$w'\in H$, the central average bound gives

$$
\bigl|f^1(g\,y^{-1}ny)-f^1(g)\bigr|=\bigl|f^1(gw')-f^1(g)\bigr|\le M\mu_B\,e^{-u}.
$$
