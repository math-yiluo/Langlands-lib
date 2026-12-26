# Proof of the existence of the inner model of a connected enlargement

The theorem `enlargementInner` proves `EnlargementInnerStatement`
(module `Langlands.Stabilization.TwistedElliptic.EnlargementInner`): for
a connected enlargement `P : Enlargement M R` and a twisted inner form
`D : TwistedInnerForm θ L`, the type `P.Inner D` is nonempty. The proof
is `Enlargement.nonempty_inner`.

Write \(\overline F\) for the algebraic closure, \(G_1^* =\) `P.H`,
\(j =\) `P.j`, \(z =\) `P.z` and \(u =\) `D.u`.

## Centrality of the image of a central point

`Enlargement.commute_onPoints_j` shows that if \(d\in G^*(\overline F)\)
is a central point (`IsCentralPoint d`), then \(j(d)\) commutes with every
\(g\in G_1^*(\overline F)\).

* The multiplication \(Z\times G^*\to G_1^*\), `subgroupMultiplication P.z P.j`,
  is surjective and locally of finite presentation (fields `P.surjective`
  and `P.presentation`). Its source is affine, since tori and connected
  reductive groups are affine (`IsTorus.isConnectedReductive_of_fieldSplitting`),
  so it is quasi-compact. By `exists_affinePoint_lift`, every
  \(g\in G_1^*(\overline F)\) is \(z(a)\,j(b)\) with \(a\in Z(\overline F)\),
  \(b\in G^*(\overline F)\).
* \(z(a)\) lies in the scheme centre of \(G_1^*\) by `P.central`, so it
  commutes with \(j(d)\) (`commute_of_mem_center`).
* \(d\) commutes with \(b\), so \(j(d)\) commutes with \(j(b)\).

## The twisting cochain

Let \(c_\sigma = j(u_\sigma)\in G_1^*(\overline F)\). It is locally constant
since \(u\) is (`D.u_cont`). The coboundary \(\partial u_{\sigma,\tau} =
u_\sigma\,\sigma(u_\tau)\,u_{\sigma\tau}^{-1}\) is central (`D.defect_central`),
so it commutes with \(u_{\sigma\tau}\), which gives
\(u_{\sigma\tau}^{-1}u_\sigma\,\sigma(u_\tau) = \partial u_{\sigma,\tau}\)
(`inv_mul_eq_of_commute`). Since \(j\) is a homomorphism compatible with the
Galois action (`GaloisH1.onPoints_smul`),
\[
  c_{\sigma\tau}^{-1}\,c_\sigma\,\sigma(c_\tau) = j(\partial u_{\sigma,\tau}),
\]
which commutes with all of \(G_1^*(\overline F)\) by the previous section.
As \(G_1^*\) is connected reductive, `InnerFormCochain.isCentralPoint_of_commute`
places it in the scheme centre of \(G_1^*\).

## Twisting and descent

`Endoscopy.LocalDuality.BorelSerre.twist` (Serre's twisting by a locally
constant cochain with central coboundary, over the Galois extension
\(\overline F/F\); \(F\) has characteristic zero) gives an affine group
scheme \(B\) over \(F\) and a local isomorphism `e` from \(G_1^*\) to \(B\)
on the points of \(\mathrm{Spec}\,\overline F\), such that
\(\sigma(e(h)) = e(c_\sigma\,\sigma(h)\,c_\sigma^{-1})\) (`Twists.point`).

Let \(e_1 : G^*_{1,\overline F}\cong B_{\overline F}\) be its base-change
isomorphism (`LocalGroupIso.toBaseChangeIso`) and \(\psi_1 = e_1^{-1}\).

* **Reductivity.** \(G^*_{1,\overline F}\) is connected reductive
  (`connectedReductiveFieldExtensionStatement`), hence so is
  \(B_{\overline F}\) (`IsConnectedReductive.of_iso`), hence so is \(B\)
  (`IsConnectedReductive.of_fieldExtension`).
* **Descent.** On geometric points, \(e_1\) is `e` at the identity test
  point (`InnerFormCochain.geomIso_toBaseChangeIso`). Writing a geometric
  point of \(B\) as \(e_1(h)\), the twisting identity gives
  \[
    \psi_1(\sigma(e_1(h))) = c_\sigma\,\sigma(h)\,c_\sigma^{-1}
      = c_\sigma\,\sigma(\psi_1(e_1(h)))\,c_\sigma^{-1},
  \]
  which is the descent field of `Enlargement.Inner`.

These data form an element of `P.Inner D`.
