# Descent through a finite projection of a chart

This module extends the scheme and coefficient calculations of
`CriterionGalois` to a lift of a geometric isomorphism. It supplies the
intertwining identity needed by `diagonal_twisted_coboundary` in
`CriterionHasse` when the chart is lifted to a simply connected cover.

Let $e:G_{\overline F}\simeq H_{\overline F}$ be a group isomorphism
and $q:H\to K$ a finite group homomorphism, with $G,K$ connected
reductive. Fix $\sigma\in\Gamma_F$ and $u\in H(\overline F)$. Suppose
\[
 q(e(\sigma x))=q(u)\,q(\sigma(e(x)))\,q(u)^{-1}
 \qquad(x\in G(\overline F)).
\]
Then `HasseChart.galConj_eq` identifies the conjugate of $e$ with $e$
followed by conjugation by $u^{-1}$ as morphisms of schemes.

The proof first checks equality after projection by evaluating at every
$\sigma x$ and using the rational point criterion for a reduced source.
The two maps agree at the identity. Their quotient therefore defines a
pointed map into the finite kernel of $q_{\overline F}$. The source is
connected and reduced, so `finiteTargetOverHom_eq_one_algClosed` makes
this map constant. This cancellation works for the underlying pointed
maps without first constructing a group homomorphism out of `galConj`.

`HasseChart.wideIso` evaluates $e$ on the geometric adelic algebra
$B=\overline F\otimes_F\mathbb A_F$ using the equivalences for affine
points of a base change. Its restriction to diagonal points is
`geomIso e`, by naturality in the coefficient algebra.
`HasseChart.wideIso_action` evaluates the scheme identity above to give
\[
 e(\sigma g)=\Delta u\,\sigma(e(g))\,(\Delta u)^{-1},\qquad g\in G(B).
\]
The comparison of the coefficient action and the scheme pullback in
[`TwistedInnerForm.specSigma_action`](AdelicChartDescentProof.md) uses
both projections of the base change. The projection to $G$ records the
changed point $\sigma g$, and the other projection records the action
of $\sigma$ on $\overline F$.
