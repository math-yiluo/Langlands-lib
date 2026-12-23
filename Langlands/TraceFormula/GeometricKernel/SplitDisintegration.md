# Haar measure in the complementary split directions

Fix a twisted standard index \(J\). Write \(X\) for the ordinary relative
coroot coordinates, \(Y\) for the orbit weights and \(V\) for the kernel
of `splitProjection`. The section in `SplitProjection` gives a linear
isomorphism \(e:Y\times V\to X\).

`splitFiberMeasure` chooses the Haar measure \(dv\) such that
\[
 e_*(dy\,dv)=dx,
\]
where \(dy\) is `orbitVolume` and \(dx\) is the ordinary coordinate
volume. Indeed, transporting \(dx\) back along \(e\) gives additive Haar
measure. `WeilSiegel.exists_addHaar_prod_right` factors it with the
prescribed first measure. This incorporates any change of volume from
the choice of coordinates.

`SplitFiber` consists of \(v\), a norm-one Levi point \(m\) and a compact
point \(k\). Its measure `fiberMeasure` multiplies \(dv\) by the Levi
fundamental domain measure and compact probability measure. This product
is σ-finite because the latter two measures are finite.

Write \(r=(v,m,k)\). The value `fiberDiagonal` at \(y,r\) is the
`weightedProfile` of the relative diagonal evaluated at \(e(y,v),m,k\).
`fiberIntegrand` multiplies this value by
\(\operatorname{orbitGamma}_J(z,y-L_J t,k)\), where \(L_J\) projects the
truncation parameter. `weightedProfile_fiber` uses `splitGamma_equiv`
and a measure-preserving reassociation of products to identify both
integrability and the integral in these coordinates.

For a transported based action, `relativeIntegral_fiber` combines this
comparison with `relativeIntegral_weightedProfile`. It assumes a continuous
character trivial on rational points and the canonical split center, a
continuous compactly supported test and a set stable under rational radical
translations in the stated parabolics and rational twisted conjugation.
The quotient integrand is integrable exactly when `fiberIntegrand` is,
and the quotient integral is its product integral multiplied by a positive
factor independent of the character, test, set, parameter and translation.
The change of variables leaves the dependence of `fiberDiagonal` on \(y\)
open.
