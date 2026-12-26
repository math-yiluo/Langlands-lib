# Adelic points under the chart isomorphism of a twisted inner form

Let \(F\) be a number field, \(\bar F\) its algebraic closure and
\(B=\bar F\otimes_F\mathbb A_F\) the geometric adeles (`GeomAdeles F`).
A twisted inner form `D : TwistedInnerForm θ L` provides an isomorphism
\(\psi:G_{\bar F}\to G^*_{\bar F}\) of base changes (`D.groupIso`) and an
origin \(o\in G^*(\bar F)\) (`D.origin`), with the compatibility
\(\psi\circ\theta=\operatorname{Int}(o)\circ\theta^*\circ\psi\)
(`D.compatible`). The adelic chart map of `AdelicPrenorm` is
\(\varphi(\delta)=\psi(\delta)\,o\) on \(G(\mathbb A_F)\), with values in
\(G^*(B)\). This module computes \(\varphi\) on twisted conjugates and on
rational points. This is the bookkeeping used by Labesse,
*Stable twisted trace formula, elliptic terms* (2004), IV.2, pp. 513–515,
when the transporter of a global prenorm is formed.

## The isomorphism on geometric adelic points

`TwistedInnerForm.psiAdelic` is \(\psi\) on \(B\)-points. A \(B\)-point of
\(G\) is read as a \(B\)-point of \(G_{\bar F}\) through
`Lie.affineBaseChangeEquiv`, composed with \(\psi\), and read back in
\(G^*\). `psiAdelic_apply` records this formula, and `phiAdelic_eq` states
\(\varphi(\delta)=\psi(\operatorname{ext}\delta)\cdot\operatorname{diag}(o)\),
where `extend` extends coefficients from \(\mathbb A_F\) to \(B\) and
`diagonal` includes \(\bar F\)-points in \(B\)-points. Both hold by
definition.

`affineBaseChangeEquiv_constantPoint` identifies the constant \(B\)-point of
\(G_{\bar F}\) with value \(o\) with the diagonal point of \(o\).
Evaluating `D.compatible` on \(B\)-points gives `psiAdelic_twist`,
\[
\psi(\theta g)=\operatorname{diag}(o)\,\theta^*(\psi g)\,\operatorname{diag}(o)^{-1}.
\]
Its proof rewrites \(\theta\) as composition with the base change of
\(\theta\), applies the compatibility as an equation of morphisms of
schemes, and evaluates the inner automorphism with `comp_innerIso_hom`.
`extend_twist` states that extension of coefficients commutes with
\(\theta\).

`phiAdelic_conj` combines these. For \(\delta,y\in G(\mathbb A_F)\),
\[
\varphi\bigl(y^{-1}\delta\,\theta(y)\bigr)
 =\psi(\operatorname{ext}y)^{-1}\,\varphi(\delta)\,
  \theta^*\bigl(\psi(\operatorname{ext}y)\bigr).
\]
Since `psiAdelic` and `extend` are homomorphisms, the proof expands both
sides with `psiAdelic_twist` and closes by `group`.

## Rational points

`geomEquiv_eq_affineBaseChangeEquiv` and `geomIso_eq_affineBaseChangeEquiv`
express the comparison `geomEquiv` and the induced map `geomIso` on
geometric points in the coordinates of `Lie.affineBaseChangeEquiv` over
\(\bar F\). `affineBaseChangeEquiv_diagonal` follows from the naturality
of `Lie.affineBaseChangeEquiv` in the coefficient algebra. Extending an
\(\bar F\)-point of \(G_{\bar F}\) to \(B\) gives the diagonal point.
Combining the three comparisons gives `psiAdelic_diagonal`. On diagonal points
\(\psi\) is the geometric isomorphism `geomIso D.groupIso`.

For a rational point \(p\in G(F)\), `extend_adelicPoint` says that the
extensions \(F\to\mathbb A_F\to B\) and \(F\to\bar F\to B\) agree, because
\(F\)-algebra maps out of \(F\) are unique. `phiAdelic_adelicPoint`
concludes
\[
\varphi(p)=\operatorname{diag}\bigl(\varphi_{\bar F}(p)\bigr),
\]
where \(\varphi_{\bar F}\) is the geometric chart map `D.phi`.
