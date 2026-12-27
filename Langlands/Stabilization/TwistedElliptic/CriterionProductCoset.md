# Descent to a product representative in a stable coset

The globalization argument in Labesse, *Stable twisted trace formula,
elliptic terms* (2004), Theorem IV.2.2, pp. 514–515, changes a
representative by the enlarged stable group and descends an adelic
factor. This module isolates the descent using the discrepancy in
`AdelicPrenorm` and the chart in `AdelicChartDescentProof`. Write
\(B=\overline F\otimes_F\mathbb A_F\) and \(U_\sigma=\Delta u_\sigma\).

`Enlargement.HasGeometricTranslate` requires \(v\in I_1(B)\) and
\(x_0\in G^*(\overline F)\) such that \(i_1(v)x\) belongs to
\(j(G^*(B))\) and has discrepancy
\(j(\Delta(x_0u_\sigma\sigma(x_0)^{-1}))\) for every \(\sigma\).

## Descent inside the chart

Let \(i_1(v)x=j(g)\) and \(X_0=\Delta x_0\).
`exists_prenormTransporter_of_discrepancy` cancels the closed inclusion
\(j\), giving

\[
gU_\sigma\sigma(g)^{-1}=X_0U_\sigma\sigma(X_0)^{-1}.
\]

Choose \(a\in G(B)\) with \(\psi_B(a)=g^{-1}X_0\). The Galois
formula `psiAdelic_action` and this equality give

\[
\psi_B(\sigma a)
 = U_\sigma\sigma(g^{-1}X_0)U_\sigma^{-1}
 = g^{-1}X_0.
\]

Injectivity of the chart isomorphism gives \(\sigma a=a\). By
`exists_extend_of_fixed`, \(a\) comes from \(y\in G(\mathbb A_F)\).
This yields \(g=X_0\psi_B(\operatorname{ext}y)^{-1}\).
Conversely this expression has the specified discrepancy by
`psiAdelic_action_extend`. Thus `hasGeometricTranslate_iff` characterizes
the presence of a product representative in the given stable coset.

## The condition on a factorization

For a factorization \(A\), write its stable discrepancy factor as
\(d_\sigma=\pi_I(k_\sigma)s_\sigma\) in the enlarged group and its
geometric central cochain as \(b_\sigma\).
`Factorization.hasGeometricTranslate_iff` keeps the same chart membership
condition and rewrites the discrepancy requirement as

\[
i_1(v)d_\sigma i_1(\sigma v)^{-1}
 = j\bigl(\Delta(b_\sigma^{-1}x_0u_\sigma\sigma(x_0)^{-1})\bigr).
\]

This follows by commuting \(j(\Delta b_\sigma)\) with \(i_1(v)\).
If \(x\) is a transporter, `exists_isTransporter_of_geometricTranslate`
uses `isTransporter_stable_mul` from `CriterionStableTranslate` to show
that the product representative is a transporter as well. The arithmetic
problem of finding \(v\) and \(x_0\) from an obstruction class is separate.
