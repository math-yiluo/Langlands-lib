# The geometric chart on local representatives

In the rational comparison of Labesse, *Stable twisted trace formula,
elliptic terms*, V.3, the group isomorphism of the inner form is defined
over the algebraic closure. The subsheaf of representatives of an adelic
coset is defined over the ground field. This module gives a common language
for these two descriptions.

Let \(v:U\to\operatorname{Spec}(\overline F\otimes_F\mathbb A_F)\)
be a morphism over \(F\). The scalar map supplied by \(v\) and a point
\(y:U\to G\) give a map into the pullback \(G_{\overline F}\).
Composing with the geometric group isomorphism and projecting gives
`chart D v y`, denoted \(\psi_v(y)\). This construction commutes with
pullback in \(U\). The lemma `rebase` regards \(U\) as a test over
\(\overline F\) via the same scalar map. In these coordinates
`chart_forget` identifies the construction with `Enlargement.psi`.
This proves surjectivity on every test, compatibility with products and
inverses, and agreement with `psiAdelic` on pulled-back global points.

The identity for the twist follows by applying `D.compatible` to the
lifted point. The inner automorphism occurring there is conjugation by
the constant family of the chart origin. To compute the effect of
changing \(v\) to \(v\sigma\), the two projections of the pullback show
that the new lift is the old one followed by `galPullback`. Applying
`galConj_groupIso` gives
\[
  \psi_{v\sigma}(y)=u_\sigma^{-1}\psi_v(y)u_\sigma ,
\]
where the cochain values on the right are pulled back via \(v\).

Finally `corresponds_iff` transports the defining membership equivalence
of `Enlargement.Corresponds` across the isomorphism in `rebase`. Pullback
along this isomorphism and its inverse preserves both the coset sections
and membership in the image of the enlarged stable group.
