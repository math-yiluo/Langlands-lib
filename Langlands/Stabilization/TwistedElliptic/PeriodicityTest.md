# Uniform invariance for finite translations

These results use the finite level and compact support in `IsTest` and the
product decomposition of `AdelicGroupPoints`. Let \(j:G\to B\) be a closed
embedding and \(\varphi\) an automorphism of \(B\). We consider pairs with
\[
 j(y)=g^{-1}j(x)\varphi(g),\qquad g_\infty=1.
\]

For \(x\) in the compact support of the test, the displacement
\(g^{-1}j(x)\varphi(g)j(x)^{-1}\) is uniformly near one for \(g\) near one.
`uniform_displacement` proves this by the tube lemma, using the induced
topology on the embedded group. Take the neighbourhood in \(G(\mathbb A_F)\)
to be the inverse image of a finite left level of the test. The displacement
\(yx^{-1}\) has trivial infinite component by injectivity of \(j\) there.
Thus left invariance gives \(f(y)=f(x)\) whenever \(f(x)\ne0\). Intersecting
the neighbourhood with its inverse allows the same argument starting at
\(y\), and hence covers all pairs.

Every generator of the positive centre has trivial finite projection by
`RepresentationGrowth.finite_positivePointMap`. For \(z\) in the fixed
positive centre, \(j(z)\) consequently commutes with \(g\) by the product
decomposition. The same relation holds for \(zx,zy\), so equality of the
integrands proves equality for `fixedAverage` with any supplied measure.
