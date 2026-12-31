# The full centralizer of a special adelic endpoint

The geometric comparison in `SpecialEndpoint.geometric` has a version over a
cover of the spectrum of the geometric adeles. This matters for descent of
smoothness, which a pointwise comparison alone would not give. The construction
uses the central enlargement and transporter in Labesse, *Stable twisted trace
formula: elliptic terms* (2004), §§IV.2 and V.3, pp. 513–514 and 525–526.

Let $p$ be the inverse image of the special point $q$ under the geometric
chart. `local_twist` pulls back the multiplication map of the enlargement to
the given transporter. It writes that transporter as the product of a central
section and the image of a section in the chart. The central section is fixed
by the enlarged twist and commutes with the image of $q$. Cancel it, use
monicity of the embedding and undo the chart. After cancelling its origin,
chart injectivity gives $y\delta=p\theta(y)$ over this fppf cover.

`fixed_field` identifies the full fixed group at a field-valued section with
`Centralizer.full` by unfolding the coefficient convention. `affineNeutral_fixed`
uses the twisted conjugacy just obtained to compare the adelic fixed group,
after pullback to the cover, with the pullback of the full fixed group at $p$
over the algebraic closure. The latter group is affine and smooth by the
closed equalizer construction and Cartier smoothness in characteristic zero.
`affineNeutral_field_form` and `AffineNeutral.descend` give smoothness of the
full group and affineness of its relative identity component, first down the
fppf cover and then down the faithfully flat affine map from geometric adeles
to ordinary adeles on spectra.
