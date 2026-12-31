# The outside square for special projections

The two projections in `SpecialProjectionSlices` are the map on the inner
groups and the map $P.I\to J$ on rational models. `OutsideSquare` asks for
the following data off a finite set containing all infinite places.

* Identify the outside parts of the inner stabilizers with the outside
  parts of their rational images by transport maps, preserving supports.
* Identify the outside part of the target rational image with that of
  $J$ by an equivalence acting at each place by conjugation.
* Require the composite on the target to intertwine the inner projection
  with the map of enlarged ambient groups, and the source identification
  to intertwine the two kernel inclusions.

These conditions involve only points and maps. `OutsideSquare.slices`
constructs the neighborhoods for the outside slice conditions. Related
representatives give an open adelic projection with the source stabilizer
equal to the full preimage of the target stabilizer. The kernel map into
the source lands in that stabilizer, since its projection is the identity.

Choose a compact open subgroup of the source outside stabilizer using
closedness of the stabilizer and `exists_compact_open_outside`. Its image
is a compact open target neighborhood by continuity and openness. Take
the inverse image in the outside kernel group as the common slice.
`ProjectionOutsideSlice` gives its compactness and neighborhood property
and the first slice condition.

For the second condition, use the subgroup criterion on the preimage
of the transferred subgroup in the outside factor of $P.I$. The
algebraic square supplied by `Comparison` identifies the image in the
ambient group after projection. `pullSubgroup_image` and
`pullSubgroup_kernel` then identify the projected subgroup and the kernel
slice. Composing the two target equivalences gives exactly the transfer
prescribed for $J$.

`OutsideSquare.productBoxes` uses `innerMatched` for both groups, chooses
the hypothesized local slices for those representations at every place,
and applies `productBoxes_of_slices`.
