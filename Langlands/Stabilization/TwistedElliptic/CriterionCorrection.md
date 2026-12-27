# A sufficient correction on the simply connected stable cover

`Enlargement.hasProductTransporter_of_correction` reduces the product step
of Labesse, *Stable twisted trace formula, elliptic terms* (2004), §IV.2,
pp. 513–515, to a condition on the lifted stable cochain. This is a
derived sufficient condition for producing a representative in a specific
stable coset. The reduction assumes `InnerLaws`, `TranslateLaws` and
`ImageCovers` from `SpecialBracketReduction`. It also requires the
existence of the correction described below. It does not prove this
arithmetic existence assertion.

## Passage to the identity cycle

Suppose the given transporter \(x\) has a factorization representing the
image of the ambient class \(z\). By `ImageCovers`, choose an adelic point
\(g\) whose inner abelianization maps to the image of \(z^{-1}\).
`represents_translate` gives a factorization at \(x'=xj(\psi(g))\)
representing the identity. `Factorization.exists_unit_reduction` applies
`exists_prescribedReduction` to choose the **identity cycle** there.
The right translation preserves the condition `HasGeometricTranslate`.
Indeed, after any fixed stable left multiplication it preserves membership
in the image of \(j\) and leaves the discrepancy unchanged by descent of
\(\psi(g)\). Thus the proof only needs the transporter equations at \(x\).

## The correction equation

For this new factorization, write \(T\) for the image of its torus point,
\(r_\sigma\) for `residual`, \(X\) for the lift in the ambient cover,
\(K_\sigma\) for the image of the stable cochain `k` on that cover and
\(\pi\) for the projection to the enlargement. Write \(\gamma_h\) for
lifted conjugation by \(h\), and \(\Delta\) for the diagonal. For a point
\(v\) of the simply connected stable cover on geometric adeles let \(V\)
be its image on the ambient cover. `Factorization.IsStableCorrection`
asks that for each \(\sigma\) there be a geometric ambient covering point
\(g_\sigma\) such that
\[
 V K_\sigma = \gamma_T(\Delta g_\sigma)\,
                  \gamma_{r_\sigma}(\sigma V).
\]
Lean expresses both conjugations by their graphs. One \(v\) must work for
all \(\sigma\). No choice of a continuous lift of \(g_\sigma\) is needed.

## The lifted discrepancy

Take \(Y\) with \(\gamma_T(Y)=VX\). The inverse and cancellation rules
for this action follow from composition, uniqueness and conjugation by
the identity covering point. Write \(W_\sigma\) for the image of
\(\Delta w_0(\sigma)\) in the ambient cover. The identity cycle gives the
ambient equation with this geometric defect. By `residual_mul_action`,
\(r_\sigma\sigma T=\pi(W_\sigma)T\), so `conjugate_action` gives
\[
 \gamma_T(\sigma Y)=W_\sigma^{-1}
 \gamma_{r_\sigma}(\sigma V)\gamma_{r_\sigma}(\sigma X)W_\sigma.
\]
Multiply the ambient equation by \(V\) on the left and apply the correction
equation. Since \(\gamma_T\) fixes \(W_\sigma\), the result is
\[
 \gamma_T(Y\Delta U_\sigma)=
 \gamma_T(\Delta g_\sigma W_\sigma\,\sigma Y).
\]
Cancellation proves `diagonal_of_stableCorrection` on the cover itself.

## Return to the original transporter

The degree-zero equation writes \(T=S\Delta t\), with \(S\) the stable
torus correction and \(t\) a geometric point of the original torus, both
viewed in the enlargement. Consequently
\(S^{-1}\pi(V)x'=\Delta t\,\pi(Y)\). The multiplier belongs to the stable
group. `product_of_coverDiscrepancy` checks the discrepancy of this last
expression using the central factor of the twisting cochain, then applies
`exists_prenormTransporter_of_diagonal_lift` from `CriterionInnerHasse`.
This gives a product representative and hence `HasGeometricTranslate` at
\(x'\). Transfer the condition back to \(x\) and use the stable left action
on the original transporter to obtain `HasProductTransporter`.
