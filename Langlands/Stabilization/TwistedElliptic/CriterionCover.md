# The stable cover factor in the Langlands criterion

This is a coordinate reduction of the globalization problem in Labesse,
*Stable twisted trace formula, elliptic terms* (2004), IV.2.2,
pp. 513–515. It uses the factorization and obstruction conventions of
`ObstructionClass`. It applies also to a disconnected original stable
group. The reduction does not prove the required arithmetic existence
assertion.

## The torus correction

Fix a factorization of \(x\) and an original ambient class \(z\).
`Factorization.CoverReduction` records an ambient cycle \(Z\) in that
class, locally constant geometric defect cochains \(d_0,w_0\), a
geometric point \(t_0\) of \(T\), and a point \(a\) of \(S_1\) over
\(B=\overline F\otimes_F\mathbb A_F\). The stable and ambient equations
use \(\Delta d_0\) and \(Z.w\,\Delta w_0\) as in `HasDiagonalDefects`.
The degree-zero equation is
\[
 t=s(a)\operatorname{incl}(Z.t\,\Delta t_0).
\]
`hasDiagonalDefects_iff_coverReduction` constructs these data from
diagonal defects by `exists_torus_correction`. Conversely, applying
\(v_1\) kills \(s(a)\) and recovers the original equation with
geometric difference \(v(t_0)\).

Let \(A\) be the image of \(a\) in the enlarged group and write
\(\iota=j\Delta\). `corrected` is \(A^{-1}x\). By `CriterionOriginal`
it lies in \(j(G^*(B))\), and `isTransporter_stable_mul` preserves
the transporter equations.

## The remaining discrepancy

Use \(b_\sigma,z_\sigma\) for the geometric centralizer and twisting
factors, respectively. With the inclusion of \(T\) understood,
`CoverReduction.c` is
\[
 c_\sigma=b_\sigma^{-1}
   \bigl(r(w_{0,\sigma})t_0(\sigma t_0)^{-1}z_\sigma\bigr).
\]
This cochain is locally constant by local constancy of the orbit of
\(t_0\) and of the input cochains. Write \(S_\sigma,K_\sigma\) for the
images of the stable torus and stable simply connected factors.
Substituting `residual_of_correction` into the definition of the
residual, and commuting \(\iota(b_\sigma)\) with \(A\) and
\(\iota(z_\sigma)\) with \(\sigma A\), gives `stable_eq`
\[
 A^{-1}S_\sigma\,\sigma A=\iota(c_\sigma).
\]
The left side lies in the enlarged stable group. `mem_I_of_widePoint`
therefore gives \(c_\sigma\in I_q(\overline F)\). Substituting in the
transporter discrepancy yields `discrepancy_eq`
\[
 d_\sigma(A^{-1}x)=
 (A^{-1}K_\sigma A)\,\iota(b_\sigma c_\sigma).
\]

`CoverReduction.hasGeometricTranslate_iff` characterizes the existence
of a geometric translate in this stable coset. The correction preserves
the coset. Since the corrected point already lies in the image of \(j\),
a further stable multiplier taking it into that image must itself
lie there. The equality `Enlargement.restrict` identifies such
multipliers with images of the original stable group on \(B\)-points.
It remains to find such a multiplier and a single geometric point whose
translated twisting cochain gives the resulting discrepancy. If they
exist, `CriterionProductCoset` recovers a product transporter.
