# Rational points from diagonal chart values

Let \(F\) be a number field, \(\bar F\) its algebraic closure,
\(B=\bar F\otimes_F\mathbb A_F\) and \(\Gamma=\operatorname{Gal}(\bar F/F)\).
Write \(G^*\) for the group of the quasi-split chart `L`, \(\theta^*\) for its
twist, and \(\psi\), \(\varphi\), \(u_\sigma\) for the chart isomorphism, the
chart map and the inner cochain of a twisted inner form `D`. This module
proves the rationality statement \(G(\mathbb A_F)\cap G(\bar F)=G(F)\) in the
form needed for Labesse, *Stable twisted trace formula, elliptic terms*
(2004), Theorem IV.2.2, and the last step of the implication
"\(1\in\mathrm{obs}\Rightarrow\) global prenorm" there (p. 515, last
paragraph of the proof).

## Injectivity of \(\psi\) on adelic points

`TwistedInnerForm.psiAdelic_injective` shows the map \(\psi:G(B)\to G^*(B)\) on
geometric adelic points is injective. Through the comparison
`Lie.affineBaseChangeEquiv` of \(B\)-points of a base change with
\(B\)-points over \(F\), the map is composition with the morphism
underlying `D.groupIso.hom`. Composing further with the morphism of
`D.groupIso.inv` gives the identity (`hom_inv_id`), so equal images give
equal points.

## \(G(\mathbb A_F)\cap G(\bar F)=G(F)\)

In `TwistedInnerForm.exists_rational_of_phiAdelic_eq_diagonal`, let \(G\) be
connected reductive, \(\delta\in G(\mathbb A_F)\) and \(g\in G^*(\bar F)\)
with \(\varphi(\delta)=\operatorname{diag}(g)\) in \(G^*(B)\). Then there is
\(p\in G(F)\) with \(\delta\) equal to the adelic point of \(p\) and
\(\varphi(p)=g\).

Proof. Since \(\varphi(\delta)=\psi(\operatorname{ext}\delta)\cdot
\operatorname{origin}\) (`phiAdelic_eq`) and \(\psi\) commutes with the
diagonal (`psiAdelic_diagonal`), the point \(\operatorname{ext}\delta\) and
the diagonal point of \(\psi^{-1}(g\,\operatorname{origin}^{-1})\) have the
same image under \(\psi\). By injectivity they are equal. So the image of
\(\delta\) under \(\mathbb A_F\to\bar F\otimes\mathbb A_F\) comes from
\(G(\bar F)\). `Elliptic.exists_affineMap_ofId_eq_of_includeRight`, with
the injectivity of \(F\to\mathbb A_F\)
(`NumberField.AdeleRing.algebraMap_injective`), gives an \(F\)-point \(z\)
whose image is \(\delta\). Let \(p\) correspond to \(z\) under
`GaloisPointComparison.rationalCoeffEquiv`. Then \(\delta\) is the adelic
point of \(p\). The diagonal map \(G(\bar F)\to G(B)\) is injective
(`CocharacterDatum.affineMap_injective`, since \(\bar F\to B\) is
injective), and the diagonal of the geometric point of \(p\) is
\(\operatorname{ext}\delta\) (`extend_adelicPoint`). Hence the geometric
point of \(p\) is \(\psi^{-1}(g\,\operatorname{origin}^{-1})\), and
\(\varphi(p)=g\) by the definition of the chart map.

## The translated cochain

For \(x\in G^*(\bar F)\) the cochain
\(\sigma\mapsto x\,u_\sigma\,\sigma(x)^{-1}\) is `D.translatedCochain x`.

- `TwistedInnerForm.defect_translatedCochain` shows that its defect equals the
  defect of \(u\). Expanding, the defect is \(x\,d_{\sigma,\tau}\,x^{-1}\),
  where \(d_{\sigma,\tau}\) is the defect of \(u\). It is central
  (`D.defect_central`), so it commutes with \(x\)
  (`InnerFormTransport.commute_of_isCentralPoint`).
- `TwistedInnerForm.translatedCochain_isLocallyConstant` shows it is locally
  constant on \(\Gamma\). It is obtained from the locally constant \(u\)
  and the locally constant orbit map \(\sigma\mapsto\sigma(x)\)
  (`StableIndexCount.smul_locallyConstant`) by a pointwise operation.

## The final step

In `TwistedInnerForm.hasGlobalPrenorm_of_geometric`, let \(G\) be connected
reductive, \(q\in G^*(\bar F)\) a special point with \(I_q\le J_q\), and
\(\delta,y\in G(\mathbb A_F)\), \(x_1\in G^*(\bar F)\) such that

- \(\operatorname{diag}(x_1)\,\varphi(y^{-1}\delta\,\theta(y))\,
  \theta^*(\operatorname{diag}x_1)^{-1}=\operatorname{diag}(q)\) in
  \(G^*(B)\), and
- for every \(\sigma\), \(x_1u_\sigma\sigma(x_1)^{-1}=b_\sigma c_\sigma\)
  with \(b_\sigma\) in the centre of \(J_q\) (`L.centerJ q`) and
  \(c_\sigma\in I_q\).

Then `D.HasGlobalPrenorm δ q` holds.

Proof. The first condition gives
\(\varphi(y^{-1}\delta\theta(y))=\operatorname{diag}(x_1^{-1}q\,
\theta^*(x_1))\), using `wideMap_diagonal`. By the previous section,
\(y^{-1}\delta\theta(y)\) is the adelic point of some \(p\in G(F)\) with
\(\varphi(p)=x_1^{-1}q\,\theta^*(x_1)\), so `D.translate x₁ p = q`. Since
\(p\) is rational, the published characterization `twistedInnerForm_forall`
gives `D.Descent (D.translate x₁ p) (D.translatedCochain x₁)`, that is,
`D.Descent q (D.translatedCochain x₁)`. Take the special pair
\(A_0\) at \(q\) and replace its cochain by
\(a_\sigma=x_1u_\sigma\sigma(x_1)^{-1}\). We have
\(a_\sigma=b_\sigma c_\sigma\in J_q\), as \(b_\sigma\in J_q\) and
\(c_\sigma\in I_q\le J_q\). The previous section supplies the defect and
local constancy conditions. Together with the descent condition just
obtained, these give an L-pair.

It is special because the point is unchanged and \(\operatorname{Int}(a_\sigma)\)
agrees with \(\operatorname{Int}(c_\sigma)\) on \(I_q\). Indeed for
\(t\in I_q\), \(c_\sigma tc_\sigma^{-1}\in I_q\le J_q\) commutes with
\(b_\sigma\). The pair is a prenorm of \(p\) via \(x_1\). Together with
\(y^{-1}\delta\theta(y)=\) the adelic point of \(p\), this is the
statement `HasGlobalPrenorm`.
