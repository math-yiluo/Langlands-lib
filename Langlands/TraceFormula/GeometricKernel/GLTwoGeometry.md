# Separation and the number of rational terms in the GL₂ cusp

Assume `GLTwo.CutoffStatement`, in particular the matrix identification of
the rational Borel $B$. Put $Z=\mathfrak A_G$, $\Gamma=\mathrm{GL}_2(\mathbb Q)$,
and $A=\mathrm{GL}_2(\mathbb A_\mathbb Q)$. Write $S(C,u)$ for the points
$b\,a(u)k$ of `InSiegel C u` in `GLTwoTwist` and $h$ for `rootHeight`.

`GLTwo.GeometryStatement` asserts continuity of $a$ and a cover of
$Z\Gamma\backslash A$ by the images of $S(C,u)$ for some compact $C$
and all $u$ above some lower bound. It also asserts two estimates.

* For each compact $C$ there is $L\ge0$ such that for every $u$ and
  $x\in S(C,u)$ we have $|h(x)-u|\le L$ and
  $h(\gamma x)\le L-u$ for all $\gamma\in\Gamma\setminus B$.
* For compact $C,D$ there is $M\ge0$ such that for every $u\ge M$
  there is one finite subset of $B$ of cardinality at most $M e^u$
  containing all $\gamma\in\Gamma$ for which $z x^{-1}\gamma y\in D$
  for some $z\in Z$ and $x,y\in S(C,u)$.

The first estimate separates the identity coset in the Borel subtraction
at any fixed cutoff height sufficiently far into the cusp. The second
allows different bounded factors on the two sides and the full central
average. The exponent matters when compensating for the contraction
of the radical by $a(u)^{-1}$.

## Origin of the estimates

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 5641–5658, 6104–6116 and 6147–6158 give height and Siegel reduction.
Lines 6588–6600 and 9592–9626 use parabolic support in the geometric
estimate. The quantitative bounds here are rank-one matrix estimates.

In the covering by `PrimitiveAdelicHeight.exists_rational_parabolic_blockSiegel`
for one block, dividing out the scalar part of the positive diagonal
leaves $a(u)$ with $u$ bounded below. For $x=b\,a(u)k$, the triangular
height law gives $h(x)=u+O_C(1)$. If $\gamma x=b'k'$ is an Iwasawa
decomposition, the lower left entry of
$\gamma=b'k'k^{-1}a(u)^{-1}b^{-1}$ is
$b'_{22}(k'k^{-1})_{21}e^{-u/2}b_{11}^{-1}$ in one-based indices,
where the exponential denotes a positive idele. When this entry is nonzero
its adelic norm is one by the product formula. Compactness bounds the
other factors and the determinant norm, giving the asserted upper bound
on $h(\gamma x)$.

For the count, taking determinant norms first confines $z$ to a compact
interval of the positive centre. The rational matrix $\gamma$ then lies in
$b\,a(u)D'a(u)^{-1}c^{-1}$ with $b,c$ bounded upper triangular and $D'$
compact. The finite entries remain in fixed compact sets. The archimedean
lower left entry is $O(e^{-u})$, the diagonal entries are bounded for
$u\ge0$, and the upper right entry is $O(e^u)$. Rational numbers with
finite components in a fixed compact set have bounded denominators.
Thus the lower left entry vanishes eventually, the diagonal entries have
finitely many choices, and the upper right entry has $O(e^u)$ choices.
