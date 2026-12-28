# Components acting by inner automorphisms

`InnerComponent.sample` establishes the two expansions of Arthur's §8 for
any component containing a representative $z$ centralizing the identity
component $H=G^0$. The condition is equivalent to the conjugation action
of one representative on $H$ being inner. `Sample` requires a full Weyl
fibre and a finite elliptic transversal realizing the equality with the
recursive constants of `ConnectedTransversal`.

First obtain a sample for $H$. For finite center take the choices defining
the constants and use the recursion formula. For infinite center take any
full Weyl fibre and the empty set of elliptic representatives. All Weyl
determinants vanish by `InfiniteCenter.singular`.

Left translation by $z$ is equivariant under $H$-conjugation and leaves
centralizers in $H$ unchanged. By `ComponentCentralizer.elliptic`, this also
preserves ellipticity. The translated transversal therefore has the same
elliptic sum, including the component orders. The same translation takes a
full set of normalizer representatives over $H$ to one over the new component
without changing their action on the torus. The positive roots and the action
matrices in `fibre` are those of the original fibre, so the Weyl sums agree.

`reduce` now requires the torus comparison and the remaining comparison
`Outer` for components without such a representative and with non-toral
identity component.
