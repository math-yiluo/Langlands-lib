# Assembling adelic projection boxes from local slices

The subgroup test for a central projection asks for a preferred lift of
each target point with a specified kernel slice. `HasSlice` isolates this
condition together with the requirement that the source set map into the
target set. For a subgroup and its image, the slice is the inverse image
of the subgroup under the kernel map. For a parametrized piece, suppose
the projected parameters are injective on the chosen domain. Multiply each
lift by the image of a fixed kernel set. Projecting any equality between
such products identifies the parameters, and injectivity on the kernel
then identifies the multipliers. These are `hasSlice_subgroup` and
`hasSlice_param`.

## Separating a finite set of places

`FactorsAt` expresses membership after `finiteSetDecomposition` as one
condition on the outside group and one on each exceptional coordinate.
Functoriality of this decomposition gives the analogous criterion for the
preimage under any adelic group map. For the list products in the transport
box definition, `factorsAt_box` evaluates the allowed single-place sets at
the corresponding places. To see this, apply `IsPlacewise.split_eq_prod` to
the entire ambient group. The resulting finite-set decomposition is
injective, so both the outside and the exceptional coordinates are determined
by the product. Conversely, choose one representative for each of the
finitely many allowed coordinates to recover the list product.

## The common kernel set

`kernelRectangle` is the image under the finite-set decomposition of the
product of the prescribed kernel sets. Neighborhoods give a neighborhood
of the adelic identity. A compact outside set and local sets with compact
closures give a set with compact closure, by taking the continuous image
of the product of the compact sets.

For two measurable sets that factor at the same finite set of places,
`fiberBox_of_slices` assumes `HasSlice` outside and at each exceptional
place. The projection respects the decomposition, so it maps source to
target. Combine the preferred lifts in the factors to obtain an adelic
lift. The kernel inclusion also respects the decomposition. Testing a
kernel translate of the lift in each coordinate therefore gives precisely
membership in the kernel rectangle. This proves the `FiberBox` property
used in central integration.
