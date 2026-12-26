# Galois equivariance of the inner transport

Labesse, *Stable twisted trace formula*, §V.3, pp. 525–526, identifies
the space of special transporters at a base point with the full
\(H^0(\mathbb A_F,I_x\backslash G)\). The distinguished fiber of the
pointed-set sequence is \(I_x(\mathbb A_F)\backslash G(\mathbb A_F)\).
The corresponding restriction to one orbit in `SpecialMeasure` uses
\(g\mapsto[x\,\psi_1(g)]\) for an inner model \(B\) of the connected
enlargement \(H\). Here `Enlargement.Inner.acts` forms the product
using `Inner.wide` on `extend` for \(\psi_1\).

Right translation by \(\psi_1(g)\) preserves the discrepancy.
Thus `admissible_acts` gives admissibility of the translated
representative whenever \(x\) is admissible. The first clause of
`Enlargement.Descent` then gives membership of its class in
`Enlargement.Space`, which requires admissibility of every representative.

## Statements

Let \(Y\) be an inner model (`Enlargement.Inner`) with geometric
isomorphism \(e:B_{\bar F}\to H_{\bar F}\). Its descent law
`Inner.descent` reads, on geometric points,
\[
 e(\sigma g)=u_\sigma\,\sigma(e(g))\,u_\sigma^{-1},
\]
with \(u_\sigma\) the image under \(j\) of the value `D.u σ` of the
twisting 1-cochain. Its defect may be a nontrivial central element
(Labesse, §III.2, pp. 498–499). Write \(U_\sigma\) for the diagonal image of
\(u_\sigma\) in the geometric adelic points \(H(\bar F\otimes\mathbb A_F)\),
the factor `wideMap P.j (diagonal L.group (D.u σ))` in
`Enlargement.discrepancy`.

* `action_wide`: for every geometric adelic point \(w\) of \(B\),
  \[
   \sigma(\psi_1(w))=U_\sigma^{-1}\,\psi_1(\sigma w)\,U_\sigma .
  \]
* `discrepancy_acts`: for \(g\in B(\mathbb A_F)\), the discrepancy
  \(x\,U_\sigma\,\sigma(x)^{-1}\) of \(x\,\psi_1(g)\) equals that of \(x\).
  Indeed \(\sigma\) fixes \(\psi_1(g)\) up to the conjugation of
  `action_wide`, because `action_extend` says it fixes extended adelic
  points, and the two factors \(U_\sigma\) cancel.
* `admissible_acts`: `Enlargement.Admissible` is preserved by
  \(x\mapsto x\,\psi_1(g)\), since its only condition on \(x\) is through
  the discrepancy.

## Transport along a homomorphism over the algebraic closure

For a homomorphism \(f:G_{\bar F}\to H_{\bar F}\) of base changes,
`wideTransport f` composes with \(f\) after identifying the
\(\bar F\otimes\mathbb A_F\)-points of \(G\) with the points of
\(G_{\bar F}\) over the \(\bar F\)-algebra \(\bar F\otimes\mathbb A_F\)
(`Lie.affineBaseChangeEquiv`). `wide_eq_wideTransport` identifies
`Inner.wide` with the transport along \(e\).

`action_wideTransport` proves
\(\sigma(f_*(x))=({}^{\sigma}\!f)_*(\sigma x)\), where \({}^{\sigma}\!f\) is
`descentConjugate` along \(\operatorname{Spec}\sigma\). The Galois action
\(\sigma\otimes 1\) on \(\bar F\otimes\mathbb A_F\) is not
\(\bar F\)-linear. `sigmaTwist` reads it as an \(\bar F\)-algebra map into
the coefficient algebra twisted by \(\sigma\), and `sigmaTwist_point`
rewrites the action as the Galois test point (`Lie.galoisTestPoint`) of the
twisted point. The library lemma `galoisTestPoint_comp_of_descentPoint`
then moves \(f\) across the test point, given the descent identity
`descentPoint_comp_galoisConj`. The proof `action_wideTransport_of` keeps
both morphisms as variables with that identity as a hypothesis;
`action_wideTransport` and `action_wideTransport_of_eq` specialize it.

For a rational point \(m\) of \(H_{\bar F}\), `wideConst m` is its constant
geometric adelic point. `wideTransport_comp_innerIso` shows that following
\(f\) by the inner automorphism of \(m\) conjugates the transport by
`wideConst m`. `wideConst_eq_diagonal` identifies `wideConst m` with the
diagonal image of the corresponding \(\bar F\)-point of \(H\), through
`Lie.affineBaseChangeEquiv_constantPoint` and
`ofId_restrictScalars_eq_includeLeft`. `wideMap_diagonal` in `CriterionTransporter` says that
homomorphisms over \(F\) commute with the diagonal.

## The descent conjugate of an inner twist

`descentConjugate_eq_comp_innerIso` is the scheme form of the pointwise
law. Let \(K\) be algebraically closed over \(F\), let \(G,H\) be connected
reductive over \(F\), and let \(f:G_K\to H_K\) be an isomorphism and
\(n\in H(K)\) such that
\(\sigma(f(y))=n\,f(\sigma y)\,n^{-1}\) for all \(y\in G(K)\). Then
\({}^{\sigma}\!f=\operatorname{Int}(n)\circ f\) as morphisms of group
schemes, where \(\operatorname{Int}(n)\) is `innerIso n`.

The proof compares the two morphisms on rational points.
`map_descentConjugate_rationalConjugate` shows
\({}^{\sigma}\!f(\sigma y)=\sigma(f(y))\). For this,
`descentConjugate_eq_framed` unfolds \({}^{\sigma}\!f\) as the base change of
\(f\) along \(\operatorname{Spec}\sigma\) framed by the descent
isomorphisms. `rationalConjugate_eq_map_baseChangeSection` writes the
coefficient conjugation the same way, and the library lemma
`baseChangeSectionHom_comp_descent_fst` matches the two after projecting
to the original group. `map_comp_innerIso_hom` evaluates the inner
automorphism on points. Since conjugation by \(\sigma\) is bijective on
\(G(K)\), the two morphisms agree at every rational point.
`ext_of_points` (from `hom_ext_rationalPoints`) concludes. Its hypotheses
hold because the base change of \(G\) is smooth, hence reduced, and that
of \(H\) is affine, hence separated.

## Application to the inner model

`rationalConjugate_inner` solves the descent law of \(Y\), transferred
to rational points by `group_descent_on_points`, for \(\sigma(e(y))\):
\(\sigma(e(y))=c^{-1}e(\sigma y)c\) with \(c\) the rational point of
\(u_\sigma\) (`conj_inv_of_eq`). So `descentConjugate_inner` gives
\({}^{\sigma}e=\operatorname{Int}(c^{-1})\circ e\), and `galoisConj_inner`
restates it for the transport. `wideConst_inner` identifies
`wideConst` \(c^{-1}\) with \(U_\sigma^{-1}\). Together with
`action_wideTransport_of_eq` and `wideTransport_comp_innerIso` these give
`action_wide`.

## Lean notes

`closure% G` is local notation for the base change of \(G\) to the
algebraic closure, and `galoisConj% σ f` for `descentConjugate` along
\(\operatorname{Spec}\sigma\). The second is notation rather than a
definition because the kernel compares a constant wrapping
`descentConjugate` with `descentConjugate` itself only after a long
unfolding.
