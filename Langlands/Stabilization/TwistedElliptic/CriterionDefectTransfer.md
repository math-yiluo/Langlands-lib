# Transfer of a central defect to a quasi-split group

`Adelic.realization_of_quasiSplit` reduces the realization problem of
[CriterionDefectRealization](CriterionDefectRealization.md) to simply
connected quasi-split groups. This is an auxiliary calculation for the
geometric lift in Labesse, *Stable twisted trace formula, elliptic terms*
(2004), §IV.2, p. 515.

Write \(K=\overline F\), \(B=K\otimes_F\mathbb A_F\), and let \(\Delta\)
denote extension from \(K\) to \(B\). For a cochain \(a\) put
\[
 da(\sigma,\tau)=a_\sigma\,\sigma(a_\tau)\,a_{\sigma\tau}^{-1}.
\]
Suppose \(G\) is simply connected and \(m\) is a locally constant cochain
in \(G(B)\) with \(dm=\Delta z\) for a central \(G(K)\)-valued \(z\).
Choose a quasi-split inner form \(H\), an isomorphism \(e:G_K\to H_K\)
and a locally constant cochain \(u\) in \(H(K)\) with
\[
 e(\sigma g)=u_\sigma\,\sigma(e(g))\,u_\sigma^{-1}.
\]
Simple connectedness passes across the geometric isomorphism and descends
to \(H\). Comparing this identity for \(\sigma,\tau\) and \(\sigma\tau\)
shows that \(du\) commutes with all geometric points. Connected reductivity
then gives scheme centrality, which persists after extension to \(B\).

For a geometric cochain \(a\), `geom_defect` calculates
\[
 d(e(a)u)=e(da)\,du.
\]
In the expansion one moves \(du(\sigma,\tau)\) past \(e(a_{\sigma\tau})^{-1}\).
For the corresponding calculation on \(B\)-points, `wide_defect` uses
`galConj_eq` from [CriterionHasseChart](CriterionHasseChart.md) with the
identity of \(H\) as finite morphism. This gives the action formula on
all \(B\)-points from the one on geometric points. Consequently
\[
 m'=e_B(m)\Delta u,\qquad dm'=\Delta z',\qquad z'=e(z)\,du.
\]
Both factors of \(z'\) are central and \(m'\) is locally constant.
Apply the quasi-split hypothesis to find a locally constant \(n\) in
\(H(K)\) with \(dn=z'\). Set \(a=e^{-1}(nu^{-1})\). This cochain is
locally constant and \(e(a)u=n\), so cancellation of the common right
factor \(du\) gives \(da=z\).
