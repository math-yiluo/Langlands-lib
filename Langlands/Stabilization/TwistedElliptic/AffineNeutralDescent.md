# Descent for the neutral component

`AffineNeutral` combines smoothness of the full group with affineness over the
base of any representative of its relative identity component. This packages
the two geometric properties used for the full twisted centralizer of an
adelic section.

The relative identity component is functorial. For isomorphic full groups,
restrict the isomorphism and its inverse and cancel the open immersions to see
that the restrictions are inverse. Over a field the relative identity component
of a smooth affine group exists and its inclusion is closed, so it is affine.
Its geometric connectedness allows arbitrary base change. The comparison just
proved identifies any relative identity component of an isomorphic group with
that pullback. This proves `affineNeutral_field_form`.

`AffineNeutral.descend` uses descent for both morphism properties. First descend
smoothness of the full group. This allows base change of the relative identity
component. Then descend affineness of its structure morphism. The proof works
with either of the cover classes used in the application, fppf and fpqc.
