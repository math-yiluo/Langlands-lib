# Langlands' criterion for a global prenorm

`LanglandsCriterionStatement` states Theorem IV.2.2 of Labesse,
*Stable twisted trace formula*, pp. 514–515, using the conventions of
pp. 513–514. Let \(F\) be a number field, \(G\) a connected reductive
\(F\)-group, and \(D\) an inner twisting to the quasi-split chart. Fix an
adelic point \(\delta\) and a special point \(q\theta^*\) in that chart.

Assume that \(q\theta^*\) is a prenorm locally everywhere, in the sense
of the adelic transporter and factorization condition
`Enlargement.LocallyEverywhere` in `AdelicPrenorm`. Then
\[
  1\in\operatorname{obs}_\delta
  \quad\Longleftrightarrow\quad
  \exists y\in G(\mathbb A_F),\ p\in G(F),\quad
  y^{-1}\delta\theta(y)=p\quad\text{and}\quad
  q\theta^*\text{ is a special prenorm of }p\theta.
\]
Here group coordinates on the twisted spaces are used on both sides.
The right hand side is `TwistedInnerForm.HasGlobalPrenorm`, using the
notion of special prenorm just before III.4.9. It concerns the same
geometric point \(q\), allowing the cochain of the special pair to vary.

On the left `Enlargement.obs` in `ObstructionClass` uses all transporters.
The test asks whether at least one of their classes belongs to the image
of \(H^0_{\rm ab}(\mathbb A_F,G^*)\) in
\(H^0_{\rm ab}(\mathbb A_F/F,I^*\backslash G^*)\).
Both groups and the map are computed by the torus resolution of the
descended stable centralizer. The criterion is stated for every choice
of that descent, resolution and compatible connected enlargement. This
module states the equivalence without proving it.
