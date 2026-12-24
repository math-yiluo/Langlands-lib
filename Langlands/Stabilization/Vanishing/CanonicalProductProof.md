# From global normalization to the finite product

`canonicalProduct` proves
[CanonicalProductStatement](CanonicalProduct.md). This implements the
passage from Arthur, *A stable trace formula I*, §4 to (9.5)–(9.6)
and the three separate product formulas on p. 120.

`exists_complete` takes the union of the prescribed finite set and the
exceptional set for the base point factors, then removes $V$.
`split_global` writes a global product supported on the union of the two
disjoint finite sets as a product over each of the corresponding subtypes.
This proves `rational_product` for each of the three terms.

For `base_product` the unramified law identifies the normalized value
outside $V$ with the compact factor. Its expansion into four pieces shows
that it is one off the union. Splitting the global base point identity
`TransferData.Normalization.base` and dividing out the compact factors
gives (9.5).

At each place of $V$, `local_modified` compares with the base point and
uses the descent law to evaluate the relative factor on the matching
lifts. Expanding the product over the three indices places the change of
embedding in the third numerator alone. Taking the product over $V$
and substituting `base_product` proves the desired equality.
