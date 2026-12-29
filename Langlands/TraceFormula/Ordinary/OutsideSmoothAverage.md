# Adelic smoothness under compact averaging

Let \(j:M\to G\) be an algebraic group homomorphism between smooth affine
groups over a number field. Let \(X\) be compact with a finite Borel measure
\(\nu\), and let \(l,r:X\to G(\mathbb A)\) be continuous. For any adelically
smooth complex function \(f\) on \(G(\mathbb A)\), `InducingKernel.smooth_average`
proves that
\[
 m\longmapsto \int_X f(l(x)j(m)r(x))\,d\nu(x)
\]
is adelically smooth on \(M(\mathbb A)\). The two translation parameters
allow compact conjugation as well as the radical factor in the descent of
`OutsideKernel`. This is a consequence of the definition in
`GroupSchemeInvariantForms` and the compact integration theorem in
`CompactManifoldVectorIntegral`.

Continuity follows from joint continuity and compactness. For an infinite
slice, fix the finite component \(b\) of \(m\) and a right level \(L\)
for \(f\). The class of \(l_f(x)j_f(b)r_f(x)\) in \(G(\mathbb A_f)/L\)
has finite image since the quotient is discrete. The indicators of its
fibres are continuous. On each fibre use a fixed coset representative for
the finite argument of \(f\). The infinite argument
\(y\,j_\infty(a)\,z\) depends smoothly on \((a,y,z)\) by smoothness of
the algebraic map and Lie group multiplication. Integrating with the
indicator as weight and the continuous parameter
\((l_\infty(x),r_\infty(x))\) gives a smooth function of \(a\).
Summing over the finitely many classes proves smoothness of the slice.

The subgroup of finite \(u\) for which
\(r_f(x)^{-1}j_f(u)r_f(x)\in L\) for every \(x\) contains a neighbourhood
of the identity by the tube lemma. This gives an open right level of the
average, as can be seen by moving \(j_f(u)\) past the right translate.
