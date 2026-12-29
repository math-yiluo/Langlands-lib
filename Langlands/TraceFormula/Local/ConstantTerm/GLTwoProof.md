# The split GL₂ constant term

`Langlands.TraceFormula.Local.ConstantTerm.GLTwo.glTwo` proves
[`GLTwoStatement`](GLTwo.md) for every second countable locally compact
Hausdorff topological field \(F\) with the Borel structures in the statement.
Only the existence of the chart requires nondiscreteness.

## Constructing the chart

[`GLTwoChart`](GLTwoChart.md) reduces existence to finding a compact subgroup
\(K\) such that every row \((x,y)\) annihilates the first column of some
\(k\in K\). Applying this to the bottom row of \(g\) makes \(gk\) upper
triangular, so \(g\) factors as a diagonal matrix times an upper unipotent
matrix times \(k^{-1}\).

The proof uses the additive Haar scaling character of \(F^\times\), denoted
by \(|\cdot|\) and extended by zero. It splits according to whether the
scales of the natural numbers are bounded. The estimates in
[`FieldScaling`](FieldScaling.md) apply without choosing a norm on \(F\).

In the bounded case [`FieldCompactRing`](FieldCompactRing.md) constructs a
compact subring containing either \(z\) or \(z^{-1}\) for every \(z\).
This allows column elimination by matrices invertible over that subring.
In the unbounded case [`FieldRationalBound`](FieldRationalBound.md) bounds
the scales of rationals in \([-1,1]\). [`FieldReal`](FieldReal.md) uses this
bound to obtain a continuous ring isomorphism from \(E=\mathbb R\) or
\(\mathbb C\) onto \(F\). Over \(E\) take the unitary group. Its defining
equations are closed, and each entry has norm at most one by
`entry_norm_bound_of_unitary`, so it is compact.

For a nonzero row \((x,y)\) set
\(r=\sqrt{\lVert y\rVert^2+\lVert x\rVert^2}\) and take
\((a,b)=(y/r,-x/r)\). For the zero row take \((1,0)\). In either case
\(xa+yb=0\) and \(a\bar a+b\bar b=1\). Direct matrix multiplication shows
that appending the column \((-\bar b,\bar a)\) gives a unitary matrix.
Mapping the unitary group to the invertible matrices over the given field
preserves compactness by continuity on both matrices and inverses. Surjectivity
of the field isomorphism transports the row identity.

## Computation for every such chart

Write \(t=\operatorname{diag}(a,b)\) and \(u(x)=\left(\begin{smallmatrix}
1&x\\0&1\end{smallmatrix}\right)\). For every chart with the specified Levi
embedding and radical, [`GLTwoCoordinates`](GLTwoCoordinates.md) gives
\(\delta_B(t)=|a/b|\). For \(a\ne b\), the commutator has Jacobian
\(|1-b/a|\), and
\[
  \sqrt{\delta_B(t)}\,|1-b/a|
   = \sqrt{\left|(a-b)^2/(ab)\right|}.
\]
For Haar measures with \((u_*dx)\times dk\) satisfying the Iwasawa formula
for \(dg,dm\), set \(\nu=dx\times dk\). The same module proves
\[
 f_{M,\omega}(t)=\sqrt{|a/b|}\int_{F\times K}
     \omega(k) f(k^{-1}t u(x)k)\,d\nu(x,k).
\]
The change of variables is by a measurable equivalence. This equality of
Lean integrals requires neither a regularity hypothesis on \(t\) nor any
integrability hypothesis on \(f\). It makes no assertion of convergence.

## Normalization

The measure on \(U\times K\) follows the Iwasawa integration formula in
C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, §I.3.1, pp. 56–57
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
For the integrand and the square root of the modulus, [the definition in
`Basic`](Basic.md) follows J.-L. Waldspurger, *La formule des traces locale
tordue*, §5.4, p. 125 (`waldspurger-2012-formule-traces-locale-tordue`,
SHA-256 `1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
The latter display uses \(\omega(k)f(k^{-1}t u k)\) and the prefactor
\(\delta_B(t)^{1/2}\). The display on p. 56 of the first source instead
conjugates by \(uk\), uses the inverse character and omits the prefactor.
