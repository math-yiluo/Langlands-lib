# The residual torus equation

This module derives an identity for the coordinates of `ObstructionClass`
in the proof of Labesse, *Stable twisted trace formula, elliptic terms*
(2004), IV.2.2, pp. 513–515. It explains why the original ambient
cycle disappears from the torus part of the corrected discrepancy.

Use capital letters for images in the enlarged group on geometric
adeles. At a fixed \(\sigma\), let \(X,T,U,z,K,W\) denote the images
of the ambient lift, torus point, geometric twisting lift, central
factor, stable lift and ambient torus defect, respectively. Set
\(\rho=b\,s_\sigma z^{-1}\) as in `Factorization.residual`,
\(X'=\sigma X\) and \(T'=\sigma T\). The discrepancy equation,
using commutation of \(b\) with \(K\), gives
\[
 XT(Uz)(X'T')^{-1}=K\rho z .
\]
Projecting both lifted conjugations in `AmbientEquation` by
`project_ambient_conj` gives
\[
 X(TUT^{-1})=K(\rho X'\rho^{-1})W .
\]
Multiplication by \(Tz\) on the right and cancellation using centrality
of \(z\) give \(WT=\rho T'\). The group calculation `cancel_ambient`
implements this step. `residual_eq` identifies \(W\) via
`TorusResolution.r_spec` and `Enlargement.incl_spec`.

For `residual_of_correction`, write \(Z\) for the original ambient
cycle with coordinates \(w'_\sigma,t'\). Its last cycle equation gives
\(\sigma t'=r(w'_\sigma)t'\). Insert
\[
 w_\sigma=w'_\sigma\Delta w_{0,\sigma},\qquad
 t=s(a)\operatorname{incl}(t'\Delta t_0)
\]
into \(WT(T')^{-1}\). `torus_equation` performs the cancellation in
the commutative torus. With \(A\) the image of \(a\) and with the
inclusion of \(T\) in the original group understood, the result is
\[
 \rho=A\,j\Delta\bigl(r(w_{0,\sigma})t_0(\sigma t_0)^{-1}\bigr)
            (\sigma A)^{-1}.
\]
Only the degree-zero equation of the original ambient cycle enters this
cancellation. The stable cover defect is retained in `CriterionCover`.
