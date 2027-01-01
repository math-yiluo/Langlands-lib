# Existence, invariance and reciprocity of the orbital sign

`orbitalSign` proves `OrbitalSignStatement` by supplying the four inputs
of `orbitalSignStatement_of_inputs`. Fix a quasi-semisimple rational point
\(p\) and write \(I\) for the neutral component of its twisted centralizer.
By `neutralReductive` the group \(I\) is connected reductive. The local
comparison in `adelicEndpointLocal` identifies the neutral components at
the rational point with the base changes of this group. Uniqueness of
quasi-split inner models (`quasiSplitInnerFormModelUnique`) makes the
rank and real Killing-index signs independent of the chosen models.

Choose a quasi-split inner form of \(I\) over each finite and real
completion. Apply `kottwitzSignProductFormula` to \(I\) with these
choices. It gives finite support of the nontrivial finite-place signs and product
one after the real factors are included. Complex places contribute one
by definition. These factors witness `HasSign` at the adelic image of
\(p\) with sign one. Every other witness has the same factors.

For an adelic endpoint, `adelicEndpointLocal` gives quasi-semisimplicity
locally and comparison with the neutral component at the rational point
outside a finite set of finite places. The local signs therefore exist,
and the exceptional places together with the original support still form
a finite set. The same uniqueness argument determines the product.
Finally, right translation gives isomorphic neutral components at every
finite and real place. Applying `OrbitalSign.value_spec` at both endpoints
now expresses their chosen values as products with equal factors.
