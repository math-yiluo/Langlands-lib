# Neutral centralizers and local geometric weights

For a rational twisted semisimple point, the group acting trivially on
the orbit can be larger than the group used in the quotient integral.
The distinction affects both the measure and the character. A pinned
twist of $\mathrm{GL}_2$ already exhibits the difference.

## Source and conventions

Use C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.1–1.2, printed pp. 184–186
(`moeglin-waldspurger-2016-twisted-stabilization-1`). We specialize to
a nonarchimedean local field $F$ of characteristic zero and a connected
reductive group $G$. Choose a rational base point so the twisted space
has chart $G(F)\theta$. Write $p\theta$ for the element being integrated
and $Z$ for its full centralizer on rational points. Write $H$ for the
rational points of the algebraic identity component. This component is
taken **before** forming rational points.

| Convention | Mathematical value | Library location and scope |
| --- | --- | --- |
| Orbit and test | $x\mapsto x^{-1}p\theta(x)$, with a locally constant compactly supported test $f$ in the chart | `TwistedSpace.conj` for `SimultaneousTransfer.rationalTwist` gives this orientation. `TraceFormula.twistedOrbitalIntegral` takes any function and a measure on the full left quotient. |
| Character | Multiply by $\omega(x)$ when $\omega$ is trivial on $H$, and use the zero function otherwise | `SimultaneousTransfer.weightedOrbit` uses this convention with an explicit subgroup. The source takes a unitary character. The definition accepts characters without a continuity proof. |
| Quotient | $H\backslash G(F)$ with $dg=dh\,d\dot x$ in the quotient integration formula | `OrbitMeasure` supplies closedness, a left and right invariant Haar measure on $H$ and `IsCompatible` for the ambient and quotient measures. |
| Discriminant | $d=\lvert\det(1-A\mid\mathfrak g/\ker(1-A))\rvert_F^{1/2}$ for $A=d(\operatorname{Int}(p)\theta)$ | `sqrtDiscriminant` uses `movingDet` on the quotient and the residue-normalized absolute value. The factor multiplies the integral once. |
| Vertex | $-H_P(x)$ projected to the relative twisted height space | For $x=i(m)nk$, `Endoscopy.exp_localHeight` gives $\exp\langle\chi,H_M(m)\rangle=\lvert\chi(m)\rvert_F$. The projection and the family of charts are inputs of `ParabolicHeights`. |
| Geometric weight | $v(x)$ is the volume of the convex hull of the projected vertices | `Endoscopy.Weighted.arthurWeight` takes an explicit Haar measure. `weightHull` identifies the projected Euclidean volume with `twistedWeight` for the specified root and Levi spaces and positive orthogonal set of negative heights. |

In the equisingular semisimple case the formula in
[Equisingular](../../Langlands/TraceFormula/Local/Equisingular.md) for
$\omega|_H=1$ is

$$
J(f)=d\int_{H\backslash G(F)}
     \omega(x)f(x^{-1}p\theta(x))v(x)\,d\dot x .
$$

The character alone is the weight in
`TraceFormula.weightedOrbitalIntegral` in `AbstractSimpleWeightedStatement`.
That definition uses ordinary conjugation and requires triviality on the
full centralizer. The convex hull in `ParabolicHeights.semisimpleJ` is an
additional factor. For identification with the source one must realize
the full parabolic family with its special maximal compact in good
position, the relative projection, and the volume from the chosen
invariant positive form. Finite indexing and factorization alone do
not certify those identifications.

## Descent and control of the support

In `ParabolicHeights.Equisingular` the inclusion of the connected
centralizer factors through the common Levi. Replacing $x$ by $hx$ for
$h\in H$ translates all the vertices by the same projected negative height.
The equality `arthurWeight_add_const` is what permits `orbitWeight` to
descend. Right multiplication by the common open compact changes only
the last factor in each decomposition, so $v$ is locally constant.

For a continuous character trivial on $H$, the pullback of the density to
$G(F)$ is continuous. Its nonzero set maps into the compact support of
$f$. For a semisimple model and finite geometric outer order,
`SimultaneousTransfer.semisimpleOrbitProper` gives properness on the
neutral quotient. Thus the support is contained in the compact inverse
image of the support of $f$. These are exactly the continuity and support
conditions in `SimultaneousTransfer.orbitIntegrable`. In the other
character case the density is zero. This reasoning concerns one fixed
semisimple orbit. It gives no uniform estimate as the orbit approaches
a singular element.

## Which measure reaches the full quotient?

Let $r:H\backslash G(F)\to Z\backslash G(F)$ be the natural map. In
relative dimension zero the nonempty hull has volume one for the
unit-mass measure. If $\omega=1$, the test on the neutral quotient pulls
back from the full one. Consequently $J(f)$ is $d$ times the raw
twisted orbital integral for $r_*(d\dot x)$. For $\theta=1$ this is the
`orbitalIntegral` specialization of
[TwistedOrbital](../../Langlands/TraceFormula/TwistedOrbital.md).

An independently chosen measure $d\dot y$ on the full quotient needs a
comparison. In `SimultaneousTransfer.Components` the Haar measure on
$Z$ integrates first along $H$ with the given $dh$ and then by counting
on the finite set $H\backslash Z$. With the same ambient $dg$,
`IsCompatible.map_leftQuotientProjection` gives

$$
r_*(d\dot x)=k\,d\dot y,\qquad k=\#(H\backslash Z).
$$

For $\omega=1$ and $v=1$ one therefore divides $J$ by $k$ to get $d$
times the raw integral for $d\dot y$. Counting the geometric component
group instead requires an additional argument about rational points.
When $\omega$ is trivial on $H$ but nontrivial on $Z$, the integrand
need not descend along $r$. The theorem
`SimultaneousTransfer.centralizerIndex` proves cancellation and the
index comparison for continuous data **assuming** every element of $Z$
commutes with every element of $H$. Its measure calculation alone uses
the compatibility and counting data. The commutation assumption enters
the proof of cancellation.

## Two checks on the diagonal Levi of $\mathrm{GL}_2$

The following calculations use matrices over $F$ and
$K=\mathrm{GL}_2(\mathcal O_F)$. They test the normalizations independently
of any construction of a group-scheme chart.

**Length of the weight.** Take the upper and lower triangular Borels,
$x=\left(\begin{smallmatrix}1&b\\0&1\end{smallmatrix}\right)$ and
$R=\max(1,\lvert b\rvert_F)$. For the upper Borel the height is zero.
For the lower Borel the first diagonal absolute value is $R$ because
the first row of an element of $K$ has sup norm one. The determinant
then forces the second absolute value to be $R^{-1}$. The two projected
negative heights are $0$ and $-(\log R)(1,-1)$. Thus length is
$\log R$ for the measure giving the coroot segment mass one, or
$\sqrt 2\log R$ for the metric induced from the standard plane.

For ordinary conjugation the relative space is the quotient by the
scalar line, identified here with its orthogonal complement. For the
pinned twist
$\theta(g)=J\,{}^tg^{-1}J^{-1}=g/\det(g)$ with
$J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$,
both Borels are stable. The action on diagonal heights is
$(a,b)\mapsto(-b,-a)$. Its fixed line is the same coroot line, and
the ambient scalar line has zero fixed space. Hence the two lengths
above use the same relative line in either calculation.

**A disconnected twisted centralizer.** Take $p=\operatorname{diag}(1,-1)$.
The equation $p\theta(g)p^{-1}=g$ gives
$pgp^{-1}=\det(g)g$, hence $\det(g)=\pm1$. For determinant one the
solutions are $\operatorname{diag}(t,t^{-1})$. For determinant minus
one they are the products of these matrices with the exchange matrix
$w=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$.
The same equations hold over an algebraic closure, so the first torus
is the identity component and $k=2$. Conjugation by $w$ inverts this
torus. The commutation premise of `centralizerIndex` fails even though
the counting comparison is available with compatible measures.

The differential of $\theta$ is $X\mapsto X-\operatorname{tr}(X)I$.
After conjugation by $p$ it acts by $+1$ on the traceless diagonal line
and by $-1$ on the scalar line and the two off-diagonal lines. Thus the
moving determinant is $8$, giving $d=\lvert 8\rvert_F^{1/2}$. Ordinary
conjugation by the same $p$ fixes both diagonal lines and gives
$d=\lvert 4\rvert_F^{1/2}$. Keeping the scalar direction in the twisted
determinant matters in residue characteristic two.
