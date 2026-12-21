# Unramified extension for the split torus

Let \(F\) be a number field and \(S\) a finite set of finite places.
Include all infinite places in \(V=S\cup V_\infty\). This construction is
the function-level version for \(G=\mathbb G_m\) and \(Z=1\) of the
extension \(f\mapsto f\otimes u^V\) in J. Arthur, *A stable trace formula I.
General expansions*, §1, pp. 13–15. The outside function is the indicator
of \(\prod_{v\notin V}\mathcal O_v^\times\), with value one on this
subgroup. This is the unit convention when those groups have volume one.
The construction does not choose Haar measures.

## The two spaces

`level F S` is the open subgroup of norm-one idèles that are valuation
units outside \(V\). `restrictAt` keeps the infinite idèle and the
components indexed by \(S\). `Slice F S` is its image, with the subspace
topology from `ProductAt F S`. This specifies the height condition by
realizability with norm one and outside unit components. `project` is
the continuous surjection from `level F S` onto this image.

For `f : SliceTest F S`, a compactly supported continuous complex function
on this slice, `unramifiedExtension F S` gives a `Test F` on the entire
norm-one idèle group. The value at \(x\) is \(f(x_V)\) on `level F S`
and zero elsewhere (`unramifiedExtension_apply`). This defines a complex
linear injection. The construction applies to continuous tests without
additional smoothness or finiteness conditions. It makes no assertion about
the Hecke topology.

## Compact support

The key point is `isCompact_preimage_project`. A valuation unit and its
inverse both belong to the compact completed integer ring. Conversely,
these two membership conditions force valuation one. The closed embedding
of the units by value and inverse therefore proves `compact_units`.

Given a compact set in the slice, take its product with the product of
all finite valuation-unit groups, which is compact. `combine` keeps
the prescribed coordinates on \(V\) and uses the unit coordinates
elsewhere. The assembly map of `Langlands.Global.Arithmetic.SUnitIdeleTopology`
sends this product continuously to the idèles. Its compact image contains
every lift in `level F S`, as `assemble_combine` verifies by recovering
the outside unit coordinates and using ones for the redundant coordinates.
The norm-one subgroup is closed by continuity of the absolute value.
The level is closed there since it is an open subgroup. Pulling the compact
image back along these closed embeddings and taking the closed subset
determined by the slice condition proves the claim.

The pullback of a test now has compact support. Extension by zero from
the open level preserves continuity and compact support. The two value
formulas give linearity, and lifting an arbitrary slice point gives
`unramifiedExtension_injective`.
