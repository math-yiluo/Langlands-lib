# Concordance in a split completed tensor algebra

At a split finite place, an algebra isomorphism from the completed tensor algebra
to the product of the base completion carries the local twist to the cyclic
shift. Its entrywise map is a topological group isomorphism on invertible
matrices. `finiteSplitHaar` pulls the product-side Haar measure back using the
inverse, so its image under this group isomorphism is the original measure.

`splitFiniteConcordance` applies `areConcordant_pullback_ringEquiv` with the
identity on the ordinary coefficient field. The upper test pulls back along the
matrix isomorphism and the ordinary test stays in its original coordinates.
`finiteSplitTensor` gives the Schwartz representative of a split tensor in these
coordinates, using the compact support and local constancy of a finite product.
