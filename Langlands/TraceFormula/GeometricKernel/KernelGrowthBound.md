# A uniform bound for restricted rational sums of central averages

Let $G$ be an affine connected reductive group, locally of finite type over a
number field $F$. Write $A=G(\mathbb A_F)$, $\Gamma=G(F)$ for the rational
image `rationalSubgroup F G` and $Z$ for the full positive split centre
`RestrictionSplitCentre.canonicalSubgroup F G` with the measure
`positiveCentreHaarMeasure`. For a function $h$ on $A$ write
$h^1(g)=\int_Z h(zg)\,dz$ (`Adelic.average`). Fix a closed matrix embedding
$\rho$ of positive size, with height $H_\rho$
(`RepresentationGrowth.adelicHeight`).

`Adelic.rationalSum_average_bound` gives an integer $e\ge 0$ with the
following property. For every compact $C\subseteq A$ there is $M\ge 0$ such
that
$$
\Bigl|\sum_{\gamma\in\Gamma\cap s} h^1(x^{-1}\gamma\,\theta(y))\Bigr|
 \le M\,c\,H_\rho(x)^e
$$
for every group automorphism $\theta$ of $A$, every function $h$ supported
in $C$ with $|h|\le c$, every subset $s\subseteq A$ and all $x,y\in A$. The
left side is `rationalSum Γ θ 1 (average hG h) s x y 1`, the sum with
trivial auxiliary character and trivial radical variable. No continuity or
measurability of $h$ is assumed. If the family is not summable the Lean sum
is zero, but the proof shows that only finitely many terms are nonzero.
The exponent $e$ does not depend on $C$, $\theta$, $h$ or $s$.

This is the counting estimate behind the uniform growth of right
derivatives in [`KernelGrowthStatement`](KernelGrowth.md). There the right
derivatives of the sum are again sums of the same form, with tests supported
in one compact set. It is a derived estimate. In Labesse–Waldspurger,
*La formule des traces tordue d'après le Friday Morning Seminar*,
`labesse-waldspurger-2012-friday-morning-seminar`, file `1204.2888.tex`,
the kernel and $f^1$ are defined at lines 8617–8621, and Lemme `premaj`
(lines 8635–8654) bounds the kernel by $c(f)\,|x|^N|y|^N$. The bound here
depends on $x$ alone and is uniform in $y$. It is obtained by comparing two
contributing rational points instead of bounding each one, as explained on
the page of `KernelGrowthStatement`.

## Proof

*Central integral.* `KernelGrowthBound.norm_centralAverage_le` shows that
$|h^1(g)|\le \mu(B)\,c$ for every $g$. Here $B$ is the compact subset of $Z$
given by `CentralAverageProof.compact_multipliers` for the pair $(C,C)$. If
$z_0g\in C$, then every $z$ with $zg\in C$ satisfies
$(z_0^{-1}z)(z_0g)=zg\in C$, because $z_0$ is central
(`canonicalSubgroup_le_center`), so $z\in z_0B$. Left invariance of the Haar
measure gives $\mu(z_0B)=\mu(B)$. If no such $z_0$ exists, the integrand
vanishes.

*Norm-one projection.* `KernelGrowthBound.projection` is the second
coordinate of `intrinsicNormOneDecomposition`, composed with the inclusion
of the norm-one subgroup: the endomorphism `canonicalNormOneProjection`
followed by the subtype map. It is continuous. It kills the positive centre
(`projection_centre`) and fixes rational points (`projection_rational`, from
`rationalSubgroup_le_normOneSubgroup`). Since $x$ is the product of a central
element and its projection, conjugation by $x$ equals conjugation by its
projection (`conj_projection`).

*Counting.* Put $K=\pi(CC^{-1})$, with $\pi$ the projection. It is compact.
Suppose $\gamma$ and $\gamma_0$ both give nonzero terms. Then
$z\,x^{-1}\gamma\theta(y)\in C$ and $z_0\,x^{-1}\gamma_0\theta(y)\in C$
for some $z,z_0\in Z$, since a nonzero integral has a nonzero integrand.
Apply $\pi$ to the quotient of these two points. The factors $\theta(y)$
cancel, the central factors disappear and $\gamma\gamma_0^{-1}$ is fixed, so
$$
\gamma\gamma_0^{-1}=\pi(x)\,k\,\pi(x)^{-1}=x\,k\,x^{-1},\qquad k\in K.
$$
The map $\gamma\mapsto\gamma\gamma_0^{-1}$ is injective. Therefore the
contributing set is finite, and its size is at most that of
$\Gamma\cap xKx^{-1}$. By `adelicRationalConjugateCountingAllPoints` this is
at most $B_K H_\rho(x)^e$, with $e$ independent of the compact set. The sum
over the finite contributing set is at most $B_K H_\rho(x)^e\,\mu(B)\,c$.
