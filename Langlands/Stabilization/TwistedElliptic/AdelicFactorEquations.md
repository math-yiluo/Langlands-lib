# Toral identities for an ordinary factorization

The two identities here are consequences of `AdelicPair.Factors.Defects`
in `AdelicAbelianization`. They retain the stable toral factor as in the
unreduced complex in Labesse, *Stable twisted trace formula, elliptic
terms*, IV.1, pp. 509–510.

Write \(s_\sigma\) for the image of the stable toral factor in the enlarged
ambient torus, \(t\) for the ambient toral factor and \(r_1\) for \(r\)
followed by inclusion in the enlargement. Projection of the ambient
equation gives
\[
s_\sigma\,\sigma t=r_1(b_\sigma)t.
\]
Projection of the stable equation gives
\[
s_\sigma\,\sigma s_\tau=r_1(f(d_{\sigma,\tau}))s_{\sigma\tau}.
\]
`toral` uses `LiftedCocycle.toral_action` and cancels the inverse of the
translated factor. `toral_mul` uses `LiftedCocycle.toral_mul` in the
ambient group and injectivity of the inclusion of the torus.

`Transfers.of_defects` projects the first identity to adelic classes.
This supplies the toral hypothesis of `ToralExtension.Matches`, leaving
the two comparisons of defects and the comparison on the quotient torus.
