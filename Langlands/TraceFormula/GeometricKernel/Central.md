# Averaging over the positive split centre

`CentralAverageStatement` concerns the function $f^1$ appearing in the
trace kernel of Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 8610–8623 and §8.2, lines 9443–9456.

Let $G$ be an affine connected reductive group locally of finite type over
a number field $F$ in `Type`. Write $A=G(\mathbb A_F)$, $\Gamma$ for
the rational image, and $Z=\mathfrak A_G$ for the full positive split
centre. In left coordinates $g\delta_0$ for a rational twisted space set

$$
f^1(g)=\int_Z f(zg)\,dz.
$$

Here $dz$ is `RestrictionSplitCentre.positiveCentreHaarMeasure`, the image
of the intrinsic measure normalized by the Haar measures of $A$ and its
norm-one subgroup in `Langlands.Global.AdelicPrincipalQuotientProduct`.

Fix a compact $C\subseteq A$. The statement gives two bounds independent
of the choice of test.

* For $g$ in a compact $D$, the condition $zg\in C$ confines $z$ to a
  compact subset of $Z$.
* For any continuous group automorphism $\theta$ with continuous inverse,
  and $x,y$ in fixed compact sets $D,E$, only finitely many $\delta\in\Gamma$
  can satisfy $z(x^{-1}\delta\theta(y))\in C$ for some $z\in Z$.

For every continuous complex test supported in $C$, the central integrand
is integrable for each $g$. Its integral is continuous and invariant under
left multiplication by $Z$, and is supported in $ZC$. Thus the statement
includes `KernelTest` with trivial character and `FiniteKernel` for every
such $\theta$.

These are analytic consequences of the formula. For the first bound use
$Z\cap CD^{-1}$ and closedness of the positive split centre. This gives
compact support locally uniform in $g$ for continuity of the integral.
Invariance uses translation of Haar measure on the commutative group $Z$.
For the second bound one can apply
`Endoscopy.Truncation.KernelFinitenessProof.finite_support` to the indicator
of $ZC$, since that result requires only the support bound. The statement
uses continuity of $f$ without imposing any extra level hypothesis. It
does not assert convergence on the noncompact automorphic quotient.
