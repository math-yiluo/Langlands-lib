# Common support bounds for the central average

`Langlands.TraceFormula.GeometricKernel.centralAverageStatement` proves
[`CentralAverageStatement`](Central.md). Write $A=G(\mathbb A_F)$, $Z$ for
the full positive split centre and $\Gamma$ for the rational image. For a
compact set $C\subset A$ and a continuous complex function $f$ vanishing
off $C$, the average is

$$
f^1(g)=\int_Z f(zg)\,dz,
\qquad dz=\texttt{positiveCentreHaarMeasure}\ F\ G\ hG.
$$

This is the average in Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 8610–8623, also used in the parabolic kernel at lines 9443–9456.
The bounds below are consequences of this formula and the adelic group
structure. The normalization of $dz$ is the one fixed in
[`AdelicPrincipalQuotientProduct`](../../Global/AdelicPrincipalQuotientProduct.md).

## Two bounds independent of the function

`CentralAverageProof.compact_multipliers` takes compact $D\subset A$ and
uses the inverse image $B$ of $CD^{-1}$ under the inclusion $Z\hookrightarrow A$.
The split component is a closed immersion into an affine scheme, so its
source is affine. Thus `PositiveRealTorus.isClosed_imageSubgroup` applies,
and `canonicalSubgroup_eq_imageSubgroup` identifies its closed image with
$Z$. The inclusion is a closed embedding, so $B$ is compact. If $g\in D$
and $zg\in C$, the identity $z=(zg)g^{-1}$ puts $z$ in $B$.

`CentralAverageProof.finite_indices` uses the complex indicator of $ZC$.
For compact $D,E\subset A$ and a continuous group automorphism $\theta$
with continuous inverse, the lemma
[`KernelFinitenessProof.finite_support`](../../Endoscopy/Truncation/KernelFinitenessProof.md)
gives a finite set of $\delta\in\Gamma$ for which this indicator can be
nonzero at $u=x^{-1}\delta\theta(y)$ with $x\in D$ and $y\in E$.
The lemma requires only a support bound on the function, so it applies
even when the indicator is discontinuous. If $zu\in C$ for any $z\in Z$,
then $u=z^{-1}(zu)\in ZC$, and the indicator is one. This gives one finite
set for all $z$ before forming any integral.

## Properties of the integral

For fixed $g$, the first bound with $D=\{g\}$ gives compact support of
$z\mapsto f(zg)$. The integrand is continuous, so it is integrable for
the chosen Haar measure. For continuity at $g$, choose a compact
neighbourhood $D$ of $g$. The jointly continuous function
$(x,z)\mapsto f(zx)$ vanishes for every $x\in D$ and $z\notin B$.
Mathlib's `continuousOn_integral_of_compact_support` gives continuity of
$f^1$ on $D$, hence continuity at $g$.

The logarithmic isomorphism `positiveCentreLogEquiv` embeds $Z$ into a
commutative group. For $a,z\in Z$ we therefore have $z(ag)=(az)g$.
Left invariance of $dz$ gives $f^1(ag)=f^1(g)$.

Finally, $f^1(g)\ne 0$ implies $f(zg)\ne 0$ for some $z$, so
$g=z^{-1}(zg)\in ZC$. This proves the support clause with the original
$C$ and completes `KernelTest 1`. Applying `finite_support` directly to
$f^1$ with this same bound proves `FiniteKernel` for every such $\theta$.
