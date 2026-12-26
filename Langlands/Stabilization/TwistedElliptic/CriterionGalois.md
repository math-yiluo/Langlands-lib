# Galois descent of the chart isomorphism on geometric adelic points

Let \(F\) be a number field, \(\bar F\) its algebraic closure,
\(B=\bar F\otimes_F\mathbb A_F\) and \(\Gamma=\operatorname{Gal}(\bar F/F)\).
A twisted inner form `D : TwistedInnerForm θ L` has an isomorphism
\(\psi:G_{\bar F}\to G^*_{\bar F}\) and an inner cochain
\(u_\sigma\in G^*(\bar F)\) (`D.u`). The descent condition
`D.group_descent` gives the identity on \(\bar F\)-points
\(\psi(\sigma g)=u_\sigma\,\sigma(\psi g)\,u_\sigma^{-1}\). This module
upgrades it to an identity of morphisms of schemes. It then evaluates the
identity on \(B\)-points coming from \(G(\mathbb A_F)\). The result is the
Galois behaviour of \(\psi(y)\), \(y\in G(\mathbb A_F)\), used by Labesse,
*Stable twisted trace formula, elliptic terms* (2004), IV.2,
pp. 513–515, to compute the Galois discrepancy of a transporter.

The module sets `backward.isDefEq.respectTransparency false`. With it,
definitional unfolding through the pullbacks of the base changes behaves
as in the modules these proofs build on.

## Conjugating morphisms of base changes

`specGal σ` is \(\operatorname{Spec}\sigma\) on \(\operatorname{Spec}\bar F\),
and `specGal_comp` says that it lies over \(\operatorname{Spec}F\).
`galPullback H σ` is the induced automorphism of
\(H\times_F\bar F\), the identity on the first factor and
\(\operatorname{Spec}\sigma\) on the second. The lemmas `galPullback_fst` and
`galPullback_snd` record its projections. For a morphism
\(f:H_{1,\bar F}\to H_{2,\bar F}\) over \(\bar F\), `galConj σ f` is the
\(\sigma\)-conjugate of \(f\). Its first projection is
\(\mathrm{pr}_1\circ f\circ\) `galPullback`, and its second projection is
the structure map (`galConj_fst`).

`rationalPoint_snd`, `rationalConjugate_fst` and
`rationalConjugate_galPullback` compare these maps with
`rationalConjugate`, the Galois action on \(\bar F\)-points of a base
change. More precisely, for a section \(w\) of \(H_{\bar F}\) and its
conjugate \(\sigma w\), the identity of underlying scheme maps is
\[
\mathtt{galPullback}(H,\sigma)\circ (\sigma w)
  =w\circ\operatorname{Spec}\sigma .
\]

`TwistedInnerForm.galConj_groupIso` expresses the descent identity over
\(\bar F\) as the equation of scheme morphisms
\[
{}^\sigma\psi=\operatorname{Int}(u_\sigma^{-1})\circ\psi .
\]
For a connected reductive \(G\), the base change \(G_{\bar F}\) is reduced
and locally of finite type, because \(G\) is smooth, and \(G^*_{\bar F}\) is
separated. Two such morphisms agree when they agree on \(\bar F\)-points
(`hom_ext_rationalPoints`). Every \(\bar F\)-point is a rational conjugate
\(\sigma(w)\). On it both sides are computed from
`PinnedTwist.group_descent_on_points`, the inner automorphism being
evaluated with `comp_innerIso_hom` and `constantPoint_self`.

## Geometric adelic points

`action L.group σ` is the action of \(\sigma\) on \(B=\bar F\otimes\mathbb A_F\)
through the first factor. `specSigma_structure` says that
\(\operatorname{Spec}\) of this action lies over \(\operatorname{Spec}\sigma\).
`specSigma_extend` says that, for \(y\in G(\mathbb A_F)\), the \(B\)-point
\(\operatorname{ext}y\) of \(G_{\bar F}\) intertwines
\(\operatorname{Spec}\) of the coefficient action with `galPullback`. This is
`action_extend`, the invariance of \(\operatorname{ext}y\) under \(\Gamma\),
read on the base change.

`TwistedInnerForm.psiAdelic_action_extend` concludes, for
\(y\in G(\mathbb A_F)\) and \(\sigma\in\Gamma\),
\[
\sigma\bigl(\psi(\operatorname{ext}y)\bigr)
 =\operatorname{diag}(u_\sigma)^{-1}\,\psi(\operatorname{ext}y)\,
  \operatorname{diag}(u_\sigma).
\]
The right side is \(\psi(\operatorname{ext}y)\) followed by
\(\operatorname{Int}(u_\sigma^{-1})\). The constant point of \(u_\sigma^{-1}\)
is its diagonal point by `affineBaseChangeEquiv_constantPoint` from
`CriterionAdelic`. By `galConj_groupIso` the right side is therefore
\(\operatorname{ext}y\) followed by \({}^\sigma\psi\). The two sides are
compared on the first projection of the pullback with `galConj_fst` and
`specSigma_extend`.
