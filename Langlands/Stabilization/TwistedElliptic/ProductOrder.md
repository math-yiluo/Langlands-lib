# Products and the two localization orders

For connected reductive \(G,H\) over a number field, the two factor
inclusions induce an additive isomorphism

\[
 \operatorname{Sha}^1(F,Z(\widehat{G\times H}))
 \simeq
 \operatorname{Sha}^1(F,Z(\widehat G))\times\operatorname{Sha}^1(F,Z(\widehat H)).
\]

Here each kernel is `DualCentreSha` from `Singular.DualCentre`. Its
coefficient representation consists of complex characters of the
integral algebraic fundamental group. Pullback of characters reverses
the direction of the group scheme maps.

The proof of `dualCentreProductEquiv` has three steps.

1. Project onto each factor and include it again. The resulting two
   endomorphisms of \(G\times H\) have values whose product is the
   original point, as seen by evaluating the two coordinates.
   `Complementary.fundamental_add` shows that the induced maps on the
   algebraic fundamental group sum to the identity.
2. Precompose a character with these two maps. Their sum in additive
   character notation is the original character. Additivity of
   continuous cohomology in the coefficient morphism passes this
   identity to degree one, hence to the localization kernel.
3. Each inclusion followed by the corresponding projection is an
   identity. Functoriality of pullback gives two split maps on the
   kernels. The sum identity shows that restricting either projection's
   pullback to the opposite factor gives zero. Thus adding the two
   pullbacks gives the inverse to restriction.

Taking cardinalities and applying `ShaOne.card_product` on the
nonabelian side proves `HasShaOrder.product`. Independently,
`hasse_product` transports `ShaOne.productEquiv` through the Hasse
kernel equivalences for the two factors and the product. The Hasse
principle for each factor therefore implies the Hasse principle for the
product.

`shaOrder_iff_of_iso` transports the order identity along an
\(F\)-isomorphism. On the Hasse kernel it uses the two induced maps on
torsors, each a left inverse of the other. On the dual centre it uses
the inverse pullbacks in `dualCentreShaIso`. Thus the comparison also
applies to a group presented as a product up to rational isomorphism.

`shaOrder_product_of_linearSplitting` applies the two results when each
factor becomes a general linear group over an algebraic extension.
The extensions may differ. `shaOrder_signedUnitary_product` gives the
case of two signed unitary groups over the same quadratic extension,
including zero-dimensional factors. These identities treat the
localization orders in the elliptic comparison. They do not identify
the endoscopic data or the transfer factors of a trace formula.
